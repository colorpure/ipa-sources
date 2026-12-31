#!/usr/bin/env python3
# -*- coding: utf-8 -*-
"""ipa_source.py —— 把 GitHub Release 里的 IPA 做成 SideStore / LiveContainer / AltStore 能添加的「源」。

只依赖 Python 标准库（3.9+）。清单字段规则来自对各客户端解析源码的核对，
细节见 ../references/source-format.md。

子命令：
  init     新建源项目（生成 source.config.json）
  add      添加一个 App（GitHub 仓库，或 IPA 直链）
  remove   移除一个 App
  sync     查 Release -> 下载 IPA 读 Info.plist -> 写 apps.json 与图标
  check    校验清单规则，并逐个请求清单里的地址，确认 200 且大小一致
  inspect  读取本地 IPA 的元数据
  doctor   环境自检

安全约定：IPA 属于不可信数据，全程只用 zipfile 按成员名读取指定文件，
不调用 extract()/extractall()，所以不受压缩包路径穿越影响。
"""

from __future__ import annotations

import argparse
import base64
import hashlib
import ipaddress
import json
import os
import plistlib
import posixpath
import re
import shutil
import socket
import struct
import subprocess
import sys
import tempfile
import time
import urllib.error
import urllib.parse
import urllib.request
import zipfile
import zlib
from datetime import datetime, timezone
from email.utils import parsedate_to_datetime

VERSION = "1.0.0"
UA = f"ipa-source-generator/{VERSION} (python-urllib)"
CONFIG_NAME = "source.config.json"
MANIFEST_NAME = "apps.json"
STATE_NAME = ".ipa-source-state.json"
TMP_DIRNAME = ".ipa-source-tmp"
TOKEN_ENV = "GITHUB_TOKEN"
SKIP_DNS_ENV = "IPA_SOURCE_SKIP_DNS_CHECK"
API = "https://api.github.com"

EXIT_OK, EXIT_USAGE, EXIT_PARTIAL = 0, 1, 2

# 这些是工具按设计必须访问的 GitHub 自有域名：主机名写死在代码里、不受外部输入影响，
# 所以只校验字面量；其余域名（用户填的直链、自建站点的 baseURL）才做 DNS 解析校验。
GITHUB_TRUSTED_HOSTS = ("github.com", "api.github.com", "uploads.github.com")
GITHUB_TRUSTED_SUFFIXES = (".githubusercontent.com", ".github.io")

APP_PLIST_RE = re.compile(r"^Payload/[^/]+[.]app/Info[.]plist$")
PNG_MAGIC = bytes((0x89, 0x50, 0x4E, 0x47, 0x0D, 0x0A, 0x1A, 0x0A))
MAX_PLIST_BYTES = 16 << 20
MAX_PNG_BYTES = 20 << 20
ISO_RE = re.compile(r"^[0-9]{4}-[0-9]{2}-[0-9]{2}T[0-9]{2}:[0-9]{2}:[0-9]{2}Z$")
BUNDLE_RE = re.compile(r"^[A-Za-z0-9-]+([.][A-Za-z0-9-]+)+$")
SHA_RE = re.compile(r"^[0-9a-f]{64}$")

# 仓库里找高清图标时的路径线索与排除词（排除词用来避开桌面端、扩展等其他 target 的图标）
ICON_PATH_BAD = ("screenshot", "tests/", "test/", "node_modules", "pods/", ".build/", "/build/",
                 "carthage", "deriveddata", "dark", "tinted", "grey", "gray", "monochrome",
                 "watchos", "watchapp", "widget", "macos", "tvos", "siri", "android", "server",
                 "menubar", "/clip")
ICON_PATH_HINTS = ("appicon", "icon-1024", "icon_1024", "icon1024", "ios-icon", "/icon/", "/logo")


# ---------------------------------------------------------------- 基础工具

class UserError(Exception):
    """用法或配置错误：信息直接给用户看。"""


class SyncError(UserError):
    """单个 App 同步失败，不中断其他 App。"""


class UrlError(UserError):
    """地址没通过安全校验。"""


class HttpError(Exception):
    def __init__(self, message, status=None):
        super().__init__(message)
        self.status = status


def info(msg=""):
    print(msg, flush=True)


def warn(msg):
    print(f"  警告：{msg}", file=sys.stderr, flush=True)


def human(n):
    n = float(n)
    for unit in ("B", "KB", "MB", "GB"):
        if n < 1024 or unit == "GB":
            return f"{n:.0f} {unit}" if unit == "B" else f"{n:.2f} {unit}"
        n /= 1024
    return f"{n:.2f} GB"


def q(text):
    return urllib.parse.quote(str(text), safe="")


def put(obj, key, value):
    """值为空（None/空串/空列表）就不写这个键，避免给客户端塞无意义的字段。"""
    if value not in (None, "", [], {}):
        obj[key] = value


def compile_pattern(pattern, what):
    try:
        return re.compile(pattern, re.I)
    except re.error as e:
        raise UserError(f"{what} 不是合法正则（{pattern}）：{e}") from None


def version_tuple(text):
    m = re.fullmatch(r"v?([0-9]+(?:[.][0-9]+)*)", str(text).strip())
    return tuple(int(x) for x in m.group(1).split(".")) if m else None


def norm_tint(text):
    t = str(text).strip()
    if not re.fullmatch(r"#?[0-9A-Fa-f]{6}", t):
        raise UserError(f"tintColor 要写成 #RRGGBB（6 位十六进制），收到：{text}")
    return "#" + t[-6:].upper()


def safe_filename(text):
    out = re.sub(r"[^A-Za-z0-9._-]", "-", str(text)).strip(".-")
    return out or "app"


def absdir(path):
    d = os.path.abspath(os.path.expanduser(path))
    if not os.path.isdir(d):
        raise UserError(f"目录不存在：{d}")
    return d


def read_json(path, what="文件"):
    with open(path, encoding="utf-8") as fh:
        try:
            return json.load(fh)
        except ValueError as e:
            raise UserError(f"{what}不是合法 JSON（{path}）：{e}") from None


def write_json(path, obj):
    tmp = path + ".tmp"
    with open(tmp, "w", encoding="utf-8") as fh:
        json.dump(obj, fh, ensure_ascii=False, indent=2)
        fh.write("\n")
    os.replace(tmp, path)


def sha256_file(path):
    h = hashlib.sha256()
    with open(path, "rb") as fh:
        for chunk in iter(lambda: fh.read(1 << 20), b""):
            h.update(chunk)
    return h.hexdigest()


def encode_icon(icon):
    """包内图标以 base64 存进状态文件（不落成单独的文件），以后重选仓库图标时拿它做比对基准。"""
    return base64.b64encode(icon).decode("ascii") if icon else ""


def decode_icon(text):
    try:
        return base64.b64decode(text) if text else None
    except (ValueError, TypeError):
        return None


# ---------------------------------------------------------------- 地址校验与 HTTP

def ip_is_public(ip):
    return not (ip.is_loopback or ip.is_private or ip.is_reserved
                or ip.is_link_local or ip.is_multicast or ip.is_unspecified)


def is_https_url(url):
    parts = urllib.parse.urlsplit(str(url))
    return parts.scheme == "https" and bool(parts.hostname)


def check_url(url, *, require_https=False, what="地址"):
    """发请求前校验地址：只允许 http/https，并拒绝 localhost、环回、私有和保留地址。"""
    parts = urllib.parse.urlsplit(str(url))
    if parts.scheme not in ("http", "https"):
        raise UrlError(f"{what}：只允许 http/https（{url}）")
    if require_https and parts.scheme != "https":
        raise UrlError(f"{what}：必须是 https，客户端加载不了 http 链接（{url}）")
    try:
        port = parts.port
    except ValueError:
        raise UrlError(f"{what}：端口不合法（{url}）") from None
    if parts.username or parts.password:
        raise UrlError(f"{what}：不允许带用户名或密码（{url}）")
    host = (parts.hostname or "").rstrip(".").lower()
    if not host:
        raise UrlError(f"{what}：缺少主机名（{url}）")
    if host == "localhost" or host.endswith(".localhost") or host.endswith(".local"):
        raise UrlError(f"{what}：指向本机，已拒绝（{host}）")
    try:
        literal = ipaddress.ip_address(host)
    except ValueError:
        literal = None
    if literal is not None:
        if not ip_is_public(literal):
            raise UrlError(f"{what}：是环回/私有/保留地址，已拒绝（{host}）")
        return
    trusted = host in GITHUB_TRUSTED_HOSTS or host.endswith(GITHUB_TRUSTED_SUFFIXES)
    if trusted or os.environ.get(SKIP_DNS_ENV) == "1":
        return
    try:
        infos = socket.getaddrinfo(host, port or (443 if parts.scheme == "https" else 80),
                                   proto=socket.IPPROTO_TCP)
    except socket.gaierror as e:
        raise UrlError(f"{what}：域名解析失败（{host}：{e.strerror or e}）") from None
    bad = sorted({i[4][0].split("%", 1)[0] for i in infos
                  if not ip_is_public(ipaddress.ip_address(i[4][0].split("%", 1)[0]))})
    if bad:
        raise UrlError(
            f"{what}：{host} 解析到了非公网地址 {', '.join(bad)}，已拒绝。"
            f"若本机在用 Clash / sing-box 等代理的 fake-ip 模式，这属于正常现象，"
            f"可设置 {SKIP_DNS_ENV}=1 后重试（代价：关闭基于解析地址的防护）")


class _SafeRedirect(urllib.request.HTTPRedirectHandler):
    def redirect_request(self, req, fp, code, msg, headers, newurl):
        check_url(newurl, what="重定向目标")
        new_req = super().redirect_request(req, fp, code, msg, headers, newurl)
        # urllib 默认会把 Authorization 头原样带到重定向目标；换了主机就摘掉，令牌只发给它该去的那一台
        if new_req is not None:
            old_host = (urllib.parse.urlsplit(req.full_url).hostname or "").lower()
            new_host = (urllib.parse.urlsplit(newurl).hostname or "").lower()
            if new_host != old_host:
                new_req.headers.pop("Authorization", None)
        return new_req


_OPENER = urllib.request.build_opener(_SafeRedirect)
RETRY_STATUS = {429, 500, 502, 503, 504}


def http(url, *, method="GET", headers=None, sink=None, timeout=120, retries=2):
    """发请求，每一跳重定向都会先过 check_url。

    sink 为 None 时把响应读进内存，返回 (状态码, 响应头, bytes)；
    给了 sink 则按块回调（回调返回 False 即停止读取），返回 (状态码, 响应头, 已读字节数)。
    """
    check_url(url)
    hdrs = {"User-Agent": UA, "Accept": "*/*"}
    if headers:
        hdrs.update(headers)
    last = None
    for attempt in range(retries + 1):
        req = urllib.request.Request(url, method=method, headers=hdrs)
        try:
            with _OPENER.open(req, timeout=timeout) as resp:
                if sink is None:
                    return resp.status, resp.headers, resp.read()
                total = 0
                while True:
                    chunk = resp.read(1 << 20)
                    if not chunk or sink(chunk) is False:
                        break
                    total += len(chunk)
                return resp.status, resp.headers, total
        except UrlError:
            raise
        except urllib.error.HTTPError as e:
            if e.code in RETRY_STATUS and attempt < retries:
                time.sleep(2 * (attempt + 1))
                continue
            remaining = e.headers.get("X-RateLimit-Remaining") if e.headers else None
            if e.code in (403, 429) and remaining == "0":
                hint = "：GitHub API 限额已用完，设置 GITHUB_TOKEN 可把限额从 60 次/小时提到 5000 次/小时"
            elif e.code == 404:
                hint = "：地址不存在，或仓库与 Release 是私有的"
            else:
                hint = ""
            raise HttpError(f"{method} {url} 返回 {e.code}{hint}", status=e.code) from None
        except OSError as e:  # URLError / 超时 / 连接重置 / TLS 错误都是 OSError 的子类
            last = e
            if attempt < retries:
                time.sleep(2 * (attempt + 1))
    raise HttpError(f"{method} {url} 网络错误：{last}")


def http_probe(url):
    """探测地址是否可达及其长度：优先 HEAD，拿不到时退回 Range 请求。返回 (状态码, 响应头)。"""
    status, hdrs, _ = http(url, method="HEAD")
    if status == 200 and hdrs.get("Content-Length"):
        return status, hdrs
    try:
        status2, hdrs2, _ = http(url, headers={"Range": "bytes=0-0"}, sink=lambda chunk: False)
    except HttpError:
        return status, hdrs
    return (status2, hdrs2) if status2 in (200, 206) else (status, hdrs)


def content_length(status, hdrs):
    length = hdrs.get("Content-Length")
    if not length and status == 206:
        m = re.search(r"/([0-9]+)$", hdrs.get("Content-Range") or "")
        length = m.group(1) if m else None
    try:
        return int(length) if length is not None else None
    except ValueError:
        return None


_TOKEN_CACHE = []


def github_token():
    """GitHub 令牌：优先取 GITHUB_TOKEN 环境变量；没设时退而调用 gh CLI 取已登录的凭证。

    脚本对 GitHub 只发 GET / HEAD 这类只读请求，令牌唯一的用途是把 API 限额从 60 次/小时提到 5000 次/小时。
    经代理上网时，未登录的限额按代理出口 IP 计算，常被别人用光，所以实际上应当有令牌。
    """
    if not _TOKEN_CACHE:
        token = os.environ.get(TOKEN_ENV, "").strip()
        source = "环境变量" if token else ""
        if not token and shutil.which("gh"):
            try:
                out = subprocess.run(["gh", "auth", "token"], capture_output=True, text=True, timeout=15)
                token = out.stdout.strip() if out.returncode == 0 else ""
            except (OSError, subprocess.SubprocessError):
                token = ""
            source = "gh CLI" if token else ""
        _TOKEN_CACHE.append((token, source))
        if source == "gh CLI":
            print(f"  提示：未设置 {TOKEN_ENV}，改用 gh CLI 的登录凭证"
                  f"（脚本对 GitHub 只发只读的 GET / HEAD 请求）", file=sys.stderr, flush=True)
    token, source = _TOKEN_CACHE[0]
    return token, source


def github_headers():
    h = {"Accept": "application/vnd.github+json", "X-GitHub-Api-Version": "2022-11-28"}
    token, _ = github_token()
    if token:
        h["Authorization"] = f"Bearer {token}"
    return h


def gh_api(path):
    _, _, body = http(API + path, headers=github_headers())
    try:
        return json.loads(body.decode("utf-8"))
    except (ValueError, UnicodeDecodeError):
        raise HttpError(f"GitHub API 返回了无法解析的内容：{path}") from None


def download(url, dest, *, expected_size=None, headers=None):
    """流式下载到 dest：先写 .part，字节数核对通过后再原子替换。返回 (字节数, sha256)。"""
    os.makedirs(os.path.dirname(dest) or ".", exist_ok=True)
    part = dest + ".part"
    digest = hashlib.sha256()
    try:
        with open(part, "wb") as fh:
            def sink(chunk):
                digest.update(chunk)
                fh.write(chunk)
            _, _, total = http(url, headers=headers, sink=sink)
        if expected_size is not None and total != expected_size:
            raise SyncError(f"下载得到 {total} 字节，上游声明 {expected_size} 字节：{url}")
        os.replace(part, dest)
    except BaseException:
        if os.path.exists(part):
            os.remove(part)
        raise
    return total, digest.hexdigest()


# ---------------------------------------------------------------- IPA 读取

def png_dimensions(data):
    if len(data) < 24 or not data.startswith(PNG_MAGIC) or data[12:16] != b"IHDR":
        return None
    return struct.unpack(">II", data[16:24])


def _member(zf, name, limit):
    zi = zf.getinfo(name)
    if zi.file_size > limit:
        raise SyncError(f"{name} 解压后有 {zi.file_size} 字节，超出上限，已拒绝读取")
    return zf.read(name)


def _text(value):
    if value is None:
        return ""
    return value if isinstance(value, str) else str(value)


def _profile_entitlements(data):
    start = data.find(b"<?xml")
    end = data.find(b"</plist>", start)
    if start < 0 or end < 0:
        return []
    try:
        profile = plistlib.loads(data[start:end + 8])
    except Exception:
        return []
    ents = profile.get("Entitlements")
    if not isinstance(ents, dict):
        return []
    return sorted(k for k in ents if isinstance(k, str) and k not in SIGNER_OWNED_ENTITLEMENTS)


def _best_ipa_icon(zf, app_dir, pl):
    """在 .app 顶层找 Info.plist 声明过的图标 PNG，取像素最大的那张。"""
    roots = set()
    for key in ("CFBundleIcons", "CFBundleIcons~ipad"):
        icons = pl.get(key)
        primary = icons.get("CFBundlePrimaryIcon") if isinstance(icons, dict) else None
        if not isinstance(primary, dict):
            primary = {}          # 有的包把 CFBundlePrimaryIcon 写成字符串，不能当字典用
        for item in primary.get("CFBundleIconFiles") or []:
            roots.add(re.split(r"[@~]", _text(item))[0].removesuffix(".png"))
        if primary.get("CFBundleIconName"):
            roots.add(_text(primary["CFBundleIconName"]))
    if pl.get("CFBundleIconFile"):
        roots.add(re.split(r"[@~]", _text(pl["CFBundleIconFile"]))[0].removesuffix(".png"))
    depth = app_dir.count("/") + 1
    cands = []
    for name in zf.namelist():
        if not name.startswith(app_dir + "/") or name.count("/") != depth:
            continue
        if not name.lower().endswith(".png"):
            continue
        root = re.split(r"[@~]", posixpath.basename(name)[:-4])[0]
        if roots and root not in roots:
            continue
        order = 0 if "@3x" in name else 1 if "~ipad" in name else 2 if "@2x" in name else 3
        cands.append((order, name))
    best = None
    for _, name in sorted(cands)[:16]:
        data = _member(zf, name, MAX_PNG_BYTES)
        dim = png_dimensions(data)
        if not dim:
            continue
        if best is None or min(dim) > min(best[1]):
            best = (data, dim, name)
        if min(dim) >= 180:
            break
    return best  # (bytes, (宽, 高), 成员名) 或 None


def read_ipa(path):
    """读取 IPA 元数据。只按成员名读取指定文件，解压炸弹靠 file_size 上限挡住。"""
    try:
        with zipfile.ZipFile(path) as zf:
            app_dir = next((n.rsplit("/", 1)[0] for n in zf.namelist() if APP_PLIST_RE.match(n)), None)
            if app_dir is None:
                raise SyncError("包内找不到 Payload/xxx.app/Info.plist，这不是可安装的 IPA")
            try:
                pl = plistlib.loads(_member(zf, app_dir + "/Info.plist", MAX_PLIST_BYTES))
            except plistlib.InvalidFileException:
                raise SyncError("Info.plist 无法解析") from None
            meta = {
                "bundleIdentifier": _text(pl.get("CFBundleIdentifier")),
                "version": _text(pl.get("CFBundleShortVersionString")),
                "buildVersion": _text(pl.get("CFBundleVersion")),
                "displayName": _text(pl.get("CFBundleDisplayName") or pl.get("CFBundleName")),
                "minOSVersion": _text(pl.get("MinimumOSVersion")),
                "platform": _text(pl.get("DTPlatformName")),
                "sdk": _text(pl.get("DTSDKName")),
                "privacy": {k: v for k, v in pl.items() if k.endswith("UsageDescription") and isinstance(v, str)},
                "entitlements": [],
                "warnings": [],
            }
            profile = app_dir + "/embedded.mobileprovision"
            if profile in zf.namelist():
                meta["entitlements"] = _profile_entitlements(zf.read(profile))
            primary = (pl.get("CFBundleIcons") or {}).get("CFBundlePrimaryIcon") if isinstance(pl.get("CFBundleIcons"), dict) else None
            meta["iconAsset"] = _text(primary.get("CFBundleIconName")) if isinstance(primary, dict) else ""
            if not (meta["bundleIdentifier"] and meta["version"] and meta["buildVersion"]):
                raise SyncError("Info.plist 缺少 CFBundleIdentifier / CFBundleShortVersionString / CFBundleVersion")
            if meta["platform"] == "iphonesimulator" or meta["sdk"].startswith("iphonesimulator"):
                meta["warnings"].append("这是模拟器 SDK 构建的包，装不到真机")
            icon = _best_ipa_icon(zf, app_dir, pl)
    except zipfile.BadZipFile:
        raise SyncError(f"不是有效的 IPA（zip 打不开）：{path}") from None
    meta["icon"] = icon[0] if icon else None
    meta["iconName"] = icon[2] if icon else ""
    meta["iconSize"] = list(icon[1]) if icon else None
    return meta


def placeholder_png(hex_color="#8E8E93", size=512):
    """找不到图标时生成的纯色占位图：SideStore 要求 iconURL 必填，不能留空。"""
    rgb = bytes(int(hex_color[i:i + 2], 16) for i in (1, 3, 5))
    raw = b"".join(b"\x00" + rgb * size for _ in range(size))

    def chunk(tag, payload):
        body = tag + payload
        return struct.pack(">I", len(payload)) + body + struct.pack(">I", zlib.crc32(body) & 0xFFFFFFFF)

    return (PNG_MAGIC + chunk(b"IHDR", struct.pack(">IIBBBBB", size, size, 8, 2, 0, 0, 0))
            + chunk(b"IDAT", zlib.compress(raw, 9)) + chunk(b"IEND", b""))


def raw_url(owner, repo, branch, path):
    return f"https://raw.githubusercontent.com/{q(owner)}/{q(repo)}/{q(branch)}/" + q(path)


def fetch_repo_file(owner, repo, branch, path):
    # 读 raw.githubusercontent.com 不需要令牌，所以刻意不带，免得令牌发往不必要的地址
    _, _, data = http(raw_url(owner, repo, branch, path), timeout=60)
    return data


def scan_repo(owner, repo, branch, hints, ctx, ipa_icon, icon_asset):
    """拉一次仓库文件树，同时找两样东西：高清图标、entitlements 声明。

    hints 是主 App 的名字线索（仓库名、显示名、包名末段），用来在多个 entitlements 文件、多张图标里认出主 App 的那个；
    ipa_icon / icon_asset 是包内的图标和图标资源名，作为挑图标的基准。
    返回 {"icon": (bytes, (宽, 高), 路径) 或 None, "entitlements": [键...], "entitlementsFile": 路径}。
    """
    items = [it for it in gh_api(f"/repos/{q(owner)}/{q(repo)}/git/trees/{q(branch)}?recursive=1").get("tree") or []
             if it.get("type") == "blob"]
    keys, path = _pick_repo_entitlements(items, owner, repo, branch, hints)
    return {"icon": _pick_repo_icon(items, owner, repo, branch, hints, icon_asset, ctx, ipa_icon),
            "entitlements": keys, "entitlementsFile": path}


def _scored_repo_icons(items, owner, repo, branch, hints, icon_asset):
    """给仓库里的 PNG 按路径打分并下载验证，返回 [(得分, bytes, (宽, 高), 路径)]，得分从高到低。

    hints 是主 App 的名字线索（仓库名、显示名、包名末段）：路径里带这些名字的多半是主 target 的图。
    同一个仓库常有桌面端、扩展的图标（比如 AltServer 的图就叫 Icon@1024.png），所以排除词扣分、名字线索加分。
    icon_asset 是包内 Info.plist 声明的图标资源名，能对上某个 .appiconset 目录就是强线索。
    """
    cands = []
    asset = (icon_asset or "").lower()
    for item in items:
        path = item["path"]
        low = path.lower()
        size = item.get("size") or 0
        base = low.rsplit("/", 1)[-1]
        if not low.endswith(".png") or size < 4096 or size > (15 << 20):
            continue
        score = 0
        if "appicon" in low:
            score += 4
        if "1024" in base:
            score += 3
        if any(hint in low for hint in ICON_PATH_HINTS):
            score += 2
        if base in ("icon.png", "logo.png"):
            score += 2
        if any(h and h in low for h in hints):
            score += 3
        if "/assets.xcassets/appicon.appiconset/" in low:
            score += 1  # Xcode 工程默认的主图标位置；备用图标通常放在别的目录或别的 iconset 里
        if asset and f"/{asset}.appiconset/" in low:
            score += 6  # 包内 Info.plist 声明的图标资源名，正好对上仓库里的某个 .appiconset
        if any(bad in low for bad in ICON_PATH_BAD):
            score -= 6
        if score > 0:
            cands.append((-score, -size, path))
    min_side = 128
    if not cands:
        # 连名字像图标的文件都没有：退而求其次找够大的方形 PNG（常见的是仓库根目录或 Resources 下的 Logo）。
        # 现代工程常把图标只编译进 Assets.car、包里不留 PNG，仓库几乎是高清图标的唯一来源，总比占位图强。
        min_side = 512
        for item in items:
            path = item["path"]
            low = path.lower()
            size = item.get("size") or 0
            base = low.rsplit("/", 1)[-1]
            if not low.endswith(".png") or size < 20000 or size > (15 << 20):
                continue
            if any(bad in low for bad in ICON_PATH_BAD):
                continue
            likely = any(h and h in low for h in hints) or any(w in base for w in ("logo", "icon", "app", "image"))
            cands.append((0 if likely else 1, -size, path))
    cands.sort()
    valid = []
    for neg_score, _, path in cands[:8]:
        try:
            data = fetch_repo_file(owner, repo, branch, path)
        except (HttpError, UrlError):
            continue
        dim = png_dimensions(data)
        if dim and dim[0] == dim[1] and dim[0] >= min_side:
            valid.append((-neg_score, data, dim, path))
    return valid


def _bmp_grid(raw):
    """解析 24/32 位未压缩 BMP，返回 RGB 网格（透明区域按白底合成）。解析不了返回 None。"""
    if len(raw) < 54 or raw[:2] != b"BM":
        return None
    offset = struct.unpack_from("<I", raw, 10)[0]
    width, height = struct.unpack_from("<ii", raw, 18)
    bpp, = struct.unpack_from("<H", raw, 28)
    compression, = struct.unpack_from("<I", raw, 30)
    if bpp not in (24, 32) or compression not in (0, 3) or width <= 0 or height == 0:
        return None
    bottom_up = height > 0
    rows = abs(height)
    row_size = ((bpp * width + 31) // 32) * 4
    step = bpp // 8
    if offset + row_size * rows > len(raw):
        return None
    grid = []
    for y in range(rows):
        start = offset + (rows - 1 - y if bottom_up else y) * row_size
        row = []
        for x in range(width):
            i = start + x * step
            b, g, r = raw[i], raw[i + 1], raw[i + 2]
            if step == 4:
                a = raw[i + 3] / 255.0
                r, g, b = (int(c * a + 255 * (1 - a)) for c in (r, g, b))
            row.append((r, g, b))
        grid.append(row)
    return grid


def image_grid(data, ctx):
    """把一张图缩成 16×16 的 RGB 网格，用来粗略比较两张图标是不是同一个。

    借助 macOS 自带的 sips 完成解码和缩放（这样不用装图像库）；没有 sips 或图片解不了时返回 None。
    """
    sips = shutil.which("sips")
    if not sips:
        return None
    # 临时文件名由 tempfile 生成，路径不含任何外部输入
    fd, src = tempfile.mkstemp(dir=ctx.tmp, suffix=".png")
    bmp = src[:-4] + ".bmp"
    try:
        with os.fdopen(fd, "wb") as fh:
            fh.write(data)
        subprocess.run([sips, "-s", "format", "bmp", "-z", "16", "16", src, "--out", bmp],
                       check=True, stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL, timeout=30)
        with open(bmp, "rb") as fh:
            raw = fh.read()
    except (OSError, subprocess.SubprocessError):
        return None
    finally:
        for p in (src, bmp):
            if os.path.exists(p):
                os.remove(p)
    return _bmp_grid(raw)


def grid_distance(a, b):
    """两张缩略网格每个像素 RGB 的平均差（0~255）。尺寸不同或解析失败返回 None。"""
    if not a or not b or len(a) != len(b) or any(len(x) != len(y) for x, y in zip(a, b)):
        return None
    total = n = 0
    for ra, rb in zip(a, b):
        for pa, pb in zip(ra, rb):
            total += sum(abs(x - y) for x, y in zip(pa, pb))
            n += 3
    return total / n if n else None


def _pick_repo_icon(items, owner, repo, branch, hints, icon_asset, ctx, ipa_icon):
    """挑出仓库里最像主 App 图标的高清 PNG。返回 (bytes, (宽, 高), 路径) 或 None。

    光看路径分不清「主图标」和「备用图标」（AltStore 一个仓库就内置了几十种可切换的图标），所以只要手上有包内图标，
    就把候选都缩成 16×16 与它比相似度，以最像的为准；没有包内图标、没有 sips 或都比不上时退回按路径得分挑。
    """
    valid = _scored_repo_icons(items, owner, repo, branch, hints, icon_asset)
    if not valid:
        return None
    by_path = max(valid, key=lambda c: (c[0], c[2][0]))
    ref = image_grid(ipa_icon, ctx) if ipa_icon is not None else None
    if ref is None:
        return by_path[1:]
    # 实测：同一张图标的距离在 1 以内，同应用的深色变体约 50~70，不同应用最近也有 32。
    # 所以只在距离 < 16 时才认定「就是这张」，否则宁可按路径得分挑，也不乱认。
    best = None  # (排序键, 候选)：相似度按 4 一档归并，同档内路径得分高者优先，再比谁更大
    for cand in valid:
        dist = grid_distance(ref, image_grid(cand[1], ctx))
        if dist is None:
            continue
        key = (dist // 4, -cand[0], -cand[2][0])
        if best is None or key < best[0]:
            best = (key, cand)
    return best[1][1:] if best and best[0][0] <= 3 else by_path[1:]


# 重签时由签名工具用用户自己的团队 ID 重新生成的 entitlements，不该照抄进清单
SIGNER_OWNED_ENTITLEMENTS = {"application-identifier", "com.apple.developer.team-identifier",
                             "keychain-access-groups"}
# 扩展、辅助进程、测试等 target 各有一套 entitlements，和主 App 的不同
ENTITLEMENTS_PATH_BAD = ("test", "extension", "widget", "intent", "keyboard", "watch", "notification",
                         "action", "daemon", "helper", "process", "tweak", "plugin", "framework",
                         "library", "catalyst", "debug")


# 常见 entitlement 的人话名称（与 SideStore 自带权限表里的叫法一致），只为了让提示读得懂
ENTITLEMENT_NAMES = {
    "com.apple.security.application-groups": "App Group",
    "aps-environment": "推送通知",
    "get-task-allow": "可调试，JIT 需要",
    "com.apple.developer.healthkit": "HealthKit",
    "com.apple.developer.healthkit.access": "HealthKit 访问",
    "com.apple.developer.healthkit.background-delivery": "HealthKit 后台送达",
    "com.apple.developer.kernel.increased-memory-limit": "提高内存上限",
    "com.apple.developer.kernel.extended-virtual-addressing": "扩展虚拟地址空间",
    "com.apple.developer.siri": "Siri",
    "com.apple.developer.icloud-container-identifiers": "iCloud",
    "com.apple.developer.associated-domains": "Associated Domains",
    "com.apple.developer.applesignin": "通过 Apple 登录",
    "keychain-access-groups": "钥匙串共享",
    "com.apple.developer.networking.networkextension": "网络扩展",
    "inter-app-audio": "应用间音频",
}


def describe_entitlements(keys):
    def one(key):
        name = ENTITLEMENT_NAMES.get(key)
        return f"{key}（{name}）" if name else key
    return "、".join(one(k) for k in keys)


def _pick_repo_entitlements(items, owner, repo, branch, hints=()):
    """读仓库里主 App 的 entitlements 声明（App.entitlements、entitlements.plist、entitlements.xml 等）。

    侧载应用常以未签名形式发布，包里没有 embedded.mobileprovision，权限声明只存在于仓库里。
    一个仓库常有多个 entitlements 文件（扩展、辅助进程各一份），所以按这个顺序挑：
    路径里没有 extension/process/test 等字样的 -> 文件名是 entitlements.* 通名或带主 App 名字的 ->
    目录层级浅的。返回 (键列表, 文件路径)；找不到返回 ([], "")。
    """
    cands = []
    for item in items:
        path = item["path"]
        low = path.lower()
        base = low.rsplit("/", 1)[-1]
        if not (base.endswith(".entitlements") or base.startswith("entitlements")):
            continue
        stem = base.split(".")[0]
        generic = base.startswith("entitlements") or stem == "entitlements"
        named = any(h and h in low for h in hints)
        rank = (1 if any(w in low for w in ENTITLEMENTS_PATH_BAD) else 0,
                0 if (generic or named) else 1,
                path.count("/"), len(path))
        cands.append((rank, path))
    for _, path in sorted(cands)[:4]:
        try:
            plist = plistlib.loads(fetch_repo_file(owner, repo, branch, path))
        except Exception:  # 网络错误、不是合法 plist、文件过大等都只是「这一个候选不可用」
            continue
        if isinstance(plist, dict):
            keys = sorted(k for k in plist if isinstance(k, str) and k not in SIGNER_OWNED_ENTITLEMENTS)
            return keys, path
    return [], ""


# ---------------------------------------------------------------- 文本与时间

def release_notes_to_text(body, limit=1500, more=""):
    """Release 说明转纯文本：去掉 HTML 注释（GitHub 常把模板藏在里面）、图片、标签和 Markdown 记号。

    客户端把它显示在应用详情页，太长会又占空间又拖慢清单，所以超过 limit 截断并附上 more（通常是 Release 页地址）。
    """
    if not body:
        return ""
    t = re.sub(r"<!--.*?-->", "", body, flags=re.S)
    t = re.sub(r"!\[[^\]]*\]\([^)]*\)", "", t)
    t = re.sub(r"\[([^\]]*)\]\([^)]*\)", r"\1", t)
    t = re.sub(r"</?(?:p|br|div|li|h[1-6])\b[^>]*>", "\n", t, flags=re.I)
    t = re.sub(r"</?[A-Za-z][^>]*>", "", t)
    t = re.sub(r"^#{1,6}\s*", "", t, flags=re.M)
    t = t.replace("**", "").replace("`", "")
    t = t.replace("\r\n", "\n").replace("\r", "\n")
    t = re.sub(r"\n{3,}", "\n\n", t).strip()
    return t if len(t) <= limit else t[:limit].rstrip() + "…" + more


def iso_z(value):
    """把常见时间字符串规范成 2026-11-18T10:00:00Z——三种客户端都认这一种。"""
    text = str(value or "").strip()
    dt = None
    if re.match(r"^[A-Za-z]{3},", text):
        try:
            dt = parsedate_to_datetime(text)
        except (TypeError, ValueError):
            dt = None
    else:
        try:
            dt = datetime.fromisoformat(text[:-1] + "+00:00" if text.endswith("Z") else text)
        except ValueError:
            dt = None
    if dt is None:
        raise SyncError(f"无法识别的时间格式：{value}")
    if dt.tzinfo is None:
        dt = dt.replace(tzinfo=timezone.utc)
    return dt.astimezone(timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ")


def now_z():
    return datetime.now(timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ")


# ---------------------------------------------------------------- 配置与状态

def key_of(entry, cfg=None):
    """App 在配置与状态里的唯一键。

    默认是「仓库名」或「直链地址」。同一个仓库要放多个 App 时（合集仓库、镜像仓库），
    键再加上 tagPattern / assetPattern 区分；只有该仓库在配置里出现多次时才加，
    这样单个仓库的已有状态键不变，不会触发重新下载。
    """
    if not entry.get("repo"):
        return "url:" + entry["url"]
    base = "repo:" + entry["repo"].lower()
    if cfg is None:
        return base
    repo = entry["repo"].lower()
    same = sum(1 for e in (cfg.get("apps") or []) if (e.get("repo") or "").lower() == repo)
    if same <= 1:
        return base
    extra = "|".join(x for x in (entry.get("tagPattern"), entry.get("assetPattern")) if x)
    return base + "|" + extra if extra else base


def identifier_from_url(url):
    parts = urllib.parse.urlsplit(url)
    labels = [re.sub(r"[^A-Za-z0-9-]", "-", x) for x in parts.hostname.split(".")[::-1]]
    labels += [re.sub(r"[^A-Za-z0-9-]", "-", x) for x in parts.path.split("/")]
    ident = ".".join(x.strip("-") for x in labels if x.strip("-"))
    return ident if BUNDLE_RE.match(ident) else "com.example.mysource"


def validate_config(cfg):
    src = cfg.get("source") or {}
    if not str(src.get("name") or "").strip():
        raise UserError("source.config.json 的 source.name 不能为空")
    if not str(src.get("identifier") or "").strip():
        raise UserError("source.config.json 的 source.identifier 不能为空")
    if cfg.get("mode", "direct") not in ("direct", "mirror"):
        raise UserError("source.config.json 的 mode 只能是 direct 或 mirror")
    base = str(cfg.get("baseURL") or "").strip()
    if not base:
        raise UserError("source.config.json 还没有 baseURL：填上部署后存放 apps.json 的 https 目录地址")
    if urllib.parse.urlsplit(base).query or urllib.parse.urlsplit(base).fragment:
        raise UserError(f"baseURL 不能带查询串或锚点：{base}")
    cfg["baseURL"] = base.rstrip("/")
    proxy = str(cfg.get("downloadProxy") or "").strip()
    if proxy:
        if not is_https_url(proxy):
            raise UserError(f"downloadProxy 必须是 https 地址前缀，如 https://gh-proxy.com/ ：{proxy}")
        cfg["downloadProxy"] = proxy
        if cfg.get("mode", "direct") == "mirror":
            warn("当前是 mirror 模式：下载地址指向自己的站点，downloadProxy 不会生效（二者只选其一）")
    for entry in cfg.get("apps") or []:
        for field in ("minOSVersion", "maxOSVersion"):
            if entry.get(field) and not re.fullmatch(r"[0-9]+(?:[.][0-9]+){0,2}", str(entry[field])):
                raise UserError(f"{key_of(entry)} 的 {field} 要写成 26.0 这样的版本号：{entry[field]!r}")
    for entry in cfg.get("apps") or []:
        if not entry.get("repo") and not entry.get("url"):
            raise UserError("apps 里有一项既没有 repo 也没有 url")
        for field in ("assetPattern", "tagPattern"):
            if entry.get(field):
                compile_pattern(entry[field], field)
        if entry.get("tintColor"):
            entry["tintColor"] = norm_tint(entry["tintColor"])
        if entry.get("iconURL") and not is_https_url(entry["iconURL"]):
            raise UserError(f"{key_of(entry)} 的 iconURL 必须是 https：{entry['iconURL']}")
        for shot in entry.get("screenshotURLs") or []:
            if not is_https_url(shot):
                raise UserError(f"{key_of(entry)} 的截图地址必须是 https：{shot}")


def load_config(d):
    path = os.path.join(d, CONFIG_NAME)
    if not os.path.isfile(path):
        raise UserError(f"{path} 不存在：先运行 init 新建源项目")
    cfg = read_json(path, "配置")
    cfg.setdefault("apps", [])
    validate_config(cfg)
    return cfg


def load_state(d):
    path = os.path.join(d, STATE_NAME)
    state = read_json(path, "状态") if os.path.isfile(path) else {}
    state.setdefault("apps", {})
    for st in state["apps"].values():
        st.setdefault("assets", {})
        st.setdefault("versions", [])
    return state


def ordered_versions(st):
    if st.get("order") is not None:
        return [st["assets"][aid] for aid in st["order"] if aid in st["assets"]]
    return list(st.get("versions") or [])


class Ctx:
    def __init__(self, d, cfg, args=None):
        self.d = d
        self.cfg = cfg
        self.refresh = bool(getattr(args, "refresh", False))
        self.refresh_icons = self.refresh or bool(getattr(args, "refresh_icons", False))
        self.tmp = os.path.join(d, TMP_DIRNAME)
        self._n = 0

    def next_path(self):
        self._n += 1
        return os.path.join(self.tmp, f"dl-{self._n}")

    def keep(self, entry):
        return keep_for(self.cfg, entry)


# ---------------------------------------------------------------- 清单：校验与渲染

def lint_manifest(m):
    """按三种客户端的真实解析规则检查清单，返回问题列表（空列表即通过）。纯静态，不发请求。"""
    problems = []

    def text_of(obj, key, where):
        v = obj.get(key)
        if not isinstance(v, str) or not v.strip():
            problems.append(f"{where}缺少非空字符串 {key}（SideStore / AltStore 遇到会丢弃整个 App）")
            return ""
        return v

    def url_of(obj, key, where):
        v = obj.get(key)
        if not isinstance(v, str) or not is_https_url(v):
            problems.append(f"{where}的 {key} 缺失或不是 https 地址（SideStore / AltStore 要求必填）：{v!r}")

    if not isinstance(m, dict):
        return ["清单最外层必须是一个 JSON 对象"]
    text_of(m, "name", "源")
    # identifier 在 SideStore 里已不再解码（AltGallery 的源也不写），所以不作必填；本工具自己的输出仍会带上
    if m.get("tintColor") and not re.fullmatch(r"#[0-9A-Fa-f]{6}", m["tintColor"]):
        problems.append("源的 tintColor 不是 #RRGGBB")
    if m.get("iconURL") and not is_https_url(m["iconURL"]):
        problems.append("源的 iconURL 不是 https 地址")

    apps = m.get("apps")
    if not isinstance(apps, list):
        return problems + ["apps 必须是数组"]
    seen = set()
    for i, app in enumerate(apps):
        where = f"apps[{i}]"
        bundle = text_of(app, "bundleIdentifier", where)
        text_of(app, "name", where)
        text_of(app, "developerName", where)
        text_of(app, "localizedDescription", where)
        url_of(app, "iconURL", where)
        if bundle and not BUNDLE_RE.match(bundle):
            problems.append(f"{where} 的 bundleIdentifier 不像合法包名：{bundle}")
        if bundle in seen:
            problems.append(f"bundleIdentifier 重复：{bundle}")
        seen.add(bundle)
        if app.get("tintColor") and not re.fullmatch(r"#[0-9A-Fa-f]{6}", app["tintColor"]):
            problems.append(f"{where} 的 tintColor 不是 #RRGGBB（SideStore 遇到非法值会丢弃整个 App）")
        perms = app.get("appPermissions")
        if perms is not None:
            if not isinstance(perms, dict) or not isinstance(perms.get("entitlements", []), list) \
                    or not isinstance(perms.get("privacy", {}), dict):
                problems.append(f"{where} 的 appPermissions 必须是对象 {{entitlements: [...], privacy: {{...}}}}")
            elif not all(isinstance(x, str) for x in perms.get("entitlements", [])):
                problems.append(f"{where} 的 appPermissions.entitlements 只能是字符串数组")
            elif not all(isinstance(k, str) and isinstance(v, str) for k, v in perms.get("privacy", {}).items()):
                problems.append(f"{where} 的 appPermissions.privacy 只能是「键 -> 说明文字」的对象")
        versions = app.get("versions")
        if not isinstance(versions, list) or not versions:
            problems.append(f"{where} 的 versions 必须是非空数组")
            continue
        dates = []
        for j, v in enumerate(versions):
            vw = f"{where}.versions[{j}]"
            text_of(v, "version", vw)
            if not isinstance(v.get("date"), str) or not ISO_RE.match(v["date"]):
                problems.append(f"{vw} 的 date 必须是 2026-11-18T10:00:00Z 这种格式（不能只写日期、不能带毫秒）")
            elif ISO_RE.match(v["date"]):
                dates.append(v["date"])
            if not isinstance(v.get("size"), int) or isinstance(v.get("size"), bool) or v["size"] <= 0:
                problems.append(f"{vw} 的 size 必须是正整数（字节数）：{v.get('size')!r}")
            url_of(v, "downloadURL", vw)
            if v.get("sha256") and not SHA_RE.match(str(v["sha256"])):
                problems.append(f"{vw} 的 sha256 必须是 64 位小写十六进制（SideStore 会按它校验下载内容）")
            if v.get("buildVersion") is not None and not isinstance(v["buildVersion"], str):
                problems.append(f"{vw} 的 buildVersion 必须是字符串")
            for key in ("minOSVersion", "maxOSVersion"):
                if v.get(key) is not None and not re.fullmatch(r"[0-9]+(?:[.][0-9]+){0,2}", str(v[key])):
                    problems.append(f"{vw} 的 {key} 要写成 26.0 这样的版本号：{v[key]!r}")
        if dates != sorted(dates, reverse=True):
            problems.append(f"{where} 的 versions 不是新到旧（客户端把第一条当最新版）")
    return problems


def download_url_for(v, cfg):
    """清单里写的下载地址。

    direct 模式下若配置了 downloadProxy（如 https://gh-proxy.com/ ），github.com 的地址会加上该前缀——
    手机直连 GitHub 下载 Release 经常不通。清单里带 sha256，SideStore 下载后会校验，所以走第三方代理也不怕被篡改。
    """
    url = v["downloadURL"]
    proxy = str(cfg.get("downloadProxy") or "").strip()
    if proxy and cfg.get("mode", "direct") == "direct" and urllib.parse.urlsplit(url).hostname == "github.com":
        return proxy.rstrip("/") + "/" + url
    return url


def notes_for(v, cfg):
    """写进清单的更新说明：超过 maxNotes（默认 1500 字）截断，并附上 Release 页地址。"""
    text = v.get("notes") or ""
    limit = int(cfg.get("maxNotes") or 1500)
    if len(text) <= limit:
        return text
    more = f"\n\n完整更新说明：{v['releaseURL']}" if v.get("releaseURL") else ""
    return text[:limit].rstrip() + "…" + more


def clip_text(text, limit=80):
    """截到 limit 字以内，尽量在空格或标点处断开，不把一个词切在中间。"""
    text = text or ""
    if len(text) <= limit:
        return text
    cut = text[:limit]
    break_at = max(cut.rfind(" "), cut.rfind("，"), cut.rfind("、"), cut.rfind("；"), cut.rfind("。"))
    return (cut[:break_at] if break_at >= limit * 0.6 else cut).rstrip(" ,，、；;") + "…"


def render_version(v, cfg, entry):
    out = {"version": v["version"]}
    if v.get("buildVersion"):
        out["buildVersion"] = v["buildVersion"]
        out["buildNumber"] = v["buildVersion"]  # LiveContainer 读的是这个键名
    out["date"] = v["date"]
    out["size"] = int(v["size"])
    if cfg.get("sha256", True) and v.get("sha256"):
        out["sha256"] = v["sha256"]
    # 最低系统默认读包内 MinimumOSVersion；配置里给了就以配置为准。系统上限只能来自配置（包里没有这项）
    put(out, "minOSVersion", entry.get("minOSVersion") or v.get("minOSVersion"))
    put(out, "maxOSVersion", entry.get("maxOSVersion"))
    if cfg.get("mode", "direct") == "mirror":
        out["downloadURL"] = cfg["baseURL"] + "/" + v["assetFile"]
    else:
        out["downloadURL"] = download_url_for(v, cfg)
    put(out, "localizedDescription", notes_for(v, cfg))
    return out


def render_app(entry, cfg, st):
    versions_all = ordered_versions(st)
    if not versions_all:
        return None
    base = cfg["baseURL"]
    versions = [render_version(v, cfg, entry) for v in versions_all[:keep_for(cfg, entry)]]
    latest = versions_all[0]
    bundle = latest["bundleIdentifier"]
    repo = st.get("repo") or {}
    name = entry.get("name") or latest.get("displayName") or bundle
    developer = (entry.get("developerName") or repo.get("owner")
                 or urllib.parse.urlsplit(latest["downloadURL"]).hostname or "unknown")
    app = {"name": name, "bundleIdentifier": bundle, "developerName": developer}
    # subtitle 在客户端里是一行小字，仓库简介常常是长句，截到 80 字
    put(app, "subtitle", clip_text(entry.get("subtitle", repo.get("description"))))
    app["localizedDescription"] = (entry.get("localizedDescription") or repo.get("description")
                                   or latest.get("notes") or f"{name}（{bundle}）")
    icon = st.get("icon") or {}
    icon_url = entry.get("iconURL") or (base + "/" + icon["file"] if icon.get("file") else "")
    if icon_url:
        app["iconURL"] = icon_url
    put(app, "tintColor", entry.get("tintColor"))
    put(app, "category", entry.get("category"))
    put(app, "screenshotURLs", entry.get("screenshotURLs"))

    perms = entry.get("appPermissions", "none")
    if perms == "auto" and (st.get("entitlements") or st.get("privacy")):
        app["appPermissions"] = {"entitlements": st.get("entitlements") or []}
        put(app["appPermissions"], "privacy", st.get("privacy"))
    elif isinstance(perms, dict):
        app["appPermissions"] = perms

    # 顶层镜像值：给不认 versions 的旧客户端，以及要求顶层 downloadURL 的解析路径用。
    # 更新说明不在这里重复一遍（最新版说明已在 versions[0] 里，重复会让清单体积翻倍）。
    app["version"] = latest["version"]
    app["versionDate"] = latest["date"]
    app["downloadURL"] = versions[0]["downloadURL"]
    app["size"] = versions[0]["size"]
    app["versions"] = versions
    return app


def render(cfg, state):
    src = cfg["source"]
    m = {"name": src["name"], "identifier": src["identifier"]}
    put(m, "subtitle", src.get("subtitle"))
    put(m, "description", src.get("description"))
    if state.get("sourceIcon"):
        m["iconURL"] = cfg["baseURL"] + "/" + state["sourceIcon"]["file"]
    put(m, "website", src.get("website"))
    put(m, "tintColor", src.get("tintColor"))
    m["apps"] = [a for a in (render_app(e, cfg, state["apps"].get(key_of(e, cfg)) or {}) for e in cfg["apps"]) if a]
    return m


def keep_for(cfg, entry):
    return max(1, int(entry.get("keepVersions") or cfg.get("keepVersions") or 3))


# ---------------------------------------------------------------- 同步：单 App

def fetch_and_analyze(url, ctx, expected_size=None):
    """下载一个 IPA 到临时目录，读出元数据后立刻删掉文件。返回 (版本记录, 元数据)。"""
    tmp = ctx.next_path()
    size, digest = download(url, tmp, expected_size=expected_size)
    try:
        meta = read_ipa(tmp)
    finally:
        if os.path.exists(tmp):
            os.remove(tmp)
    for w in meta["warnings"]:
        warn(f"{posixpath.basename(urllib.parse.urlsplit(url).path)}：{w}")
    ver = {
        "bundleIdentifier": meta["bundleIdentifier"],
        "version": meta["version"],
        "buildVersion": meta["buildVersion"],
        "displayName": meta["displayName"],
        "minOSVersion": meta["minOSVersion"],
        "size": size,
        "sha256": digest,
        "downloadURL": url,
        "entitlements": meta["entitlements"],
        "privacy": meta["privacy"],
        "iconAsset": meta.get("iconAsset", ""),
    }
    return ver, meta


def mirror_name(v):
    return "{}-{}-{}.ipa".format(safe_filename(v["bundleIdentifier"]),
                                 safe_filename(v["version"]), safe_filename(v["buildVersion"]))


def ensure_mirrored(v, ctx):
    """mirror 模式：保证 ipa/ 里有这个版本的副本，且字节与记录的 sha256 一致。"""
    os.makedirs(os.path.join(ctx.d, "ipa"), exist_ok=True)
    v["assetFile"] = "ipa/" + mirror_name(v)
    dest = os.path.join(ctx.d, v["assetFile"])
    if os.path.isfile(dest) and os.path.getsize(dest) == v["size"] and sha256_file(dest) == v["sha256"]:
        return
    tmp = ctx.next_path()
    download(v["downloadURL"], tmp, expected_size=v["size"])
    if sha256_file(tmp) != v["sha256"]:
        # 上游在同一地址换了内容：按新文件重新识别，并按新的版本号命名
        meta = read_ipa(tmp)
        for k in ("bundleIdentifier", "version", "buildVersion", "displayName", "minOSVersion"):
            v[k] = meta[k]
        v["size"] = os.path.getsize(tmp)
        v["sha256"] = sha256_file(tmp)
        v["assetFile"] = "ipa/" + mirror_name(v)
        dest = os.path.join(ctx.d, v["assetFile"])
    os.replace(tmp, dest)


def write_icon(data, ctx, name):
    rel = posixpath.join("icons", name)
    dest = os.path.join(ctx.d, rel)
    os.makedirs(os.path.dirname(dest), exist_ok=True)
    tmp = dest + ".tmp"
    with open(tmp, "wb") as fh:
        fh.write(data)
    os.replace(tmp, dest)
    return rel


def icon_needed(entry, st, ctx):
    """已有的图标还能不能用；能用就不必再扫仓库。"""
    if entry.get("iconURL") or entry.get("iconFile"):
        return False
    cur = st.get("icon") or {}
    expected = posixpath.join("icons", safe_filename(st["bundleIdentifier"]) + ".png")
    return not (cur.get("file") == expected and cur.get("origin") != "placeholder"
                and os.path.isfile(os.path.join(ctx.d, expected)) and not ctx.refresh_icons)


def ensure_icon(entry, st, ctx, ipa_icon, repo_icon):
    """图标优先级：配置的 iconURL > 配置的 iconFile > 仓库里的高清图 > 包内图标 > 纯色占位。

    返回一行给用户看的说明 (文字, 是否算提醒)；图标沿用上次的结果、没有新信息时返回 None。
    """
    bundle = st["bundleIdentifier"]
    rel = posixpath.join("icons", safe_filename(bundle) + ".png")
    if entry.get("iconURL"):
        st["icon"] = {"origin": "url", "url": entry["iconURL"]}
        return f"图标：使用配置的地址 {entry['iconURL']}", False
    if entry.get("iconFile"):
        src = os.path.expanduser(entry["iconFile"])
        if not os.path.isabs(src):
            src = os.path.join(ctx.d, src)
        with open(src, "rb") as fh:
            data = fh.read()
        dim = png_dimensions(data)
        if not dim:
            raise SyncError(f"图标文件不是 PNG：{src}")
        write_icon(data, ctx, safe_filename(bundle) + ".png")
        st["icon"] = {"origin": "file:" + entry["iconFile"], "file": rel, "size": list(dim)}
        return f"图标：来自配置的 {entry['iconFile']}（{dim[0]}×{dim[1]}）", False
    if not icon_needed(entry, st, ctx):
        return None
    # 仓库里的图不一定比包里的大（有的仓库只放了一张 150 的 icon.png），取两者中更大的
    ipa_side = min(png_dimensions(ipa_icon)) if ipa_icon else 0
    if repo_icon and repo_icon[1][0] >= ipa_side:
        data, dim, path = repo_icon
        write_icon(data, ctx, safe_filename(bundle) + ".png")
        st["icon"] = {"origin": "repo:" + path, "file": rel, "size": list(dim)}
        return f"图标：取自仓库 {path}（{dim[0]}×{dim[1]}）", False
    data, origin = ipa_icon, "ipa"
    if data is None and ctx.cfg.get("mode", "direct") == "mirror" and st.get("order"):
        local = os.path.join(ctx.d, st["assets"][st["order"][0]].get("assetFile", "_"))
        if os.path.isfile(local):
            data = read_ipa(local)["icon"]
    if data is None:
        data, origin = placeholder_png(entry.get("tintColor", "#8E8E93")), "placeholder"
    dim = png_dimensions(data)
    write_icon(data, ctx, safe_filename(bundle) + ".png")
    st["icon"] = {"origin": origin, "file": rel, "size": list(dim)}
    if origin == "ipa":
        return (f"图标：没有可用的高清图，用了包内最大的 {dim[0]}×{dim[1]} 图；"
                f"想要更清晰，给这个 App 设 iconFile 或 iconURL"), True
    return "图标：没找到任何图标，用了纯色占位图；请给这个 App 设 iconFile 或 iconURL", True


def print_app(title, lines, versions, icon_note):
    """一个 App 的输出：先标题，再细节，避免图标那行出现在标题前面让人看串。"""
    info(title)
    if icon_note:
        (warn if icon_note[1] else info)(f"  {icon_note[0]}" if not icon_note[1] else icon_note[0])
    for text, is_warn in lines:
        if is_warn:
            warn(text)
        else:
            info(f"  {text}")
    for text in versions:
        info(f"  {text}")


def ensure_source_icon(cfg, state, ctx):
    src = cfg["source"]
    if not src.get("iconFile"):
        return
    path = os.path.expanduser(src["iconFile"])
    if not os.path.isabs(path):
        path = os.path.join(ctx.d, path)
    with open(path, "rb") as fh:
        data = fh.read()
    if not png_dimensions(data):
        raise SyncError(f"源图标不是 PNG：{path}")
    state["sourceIcon"] = {"origin": "file:" + src["iconFile"], "file": write_icon(data, ctx, "source.png")}


def sync_repo_app(entry, st, ctx):
    owner, repo = entry["repo"].split("/", 1)
    notes = []  # (文字, 是否提醒)：等 App 的标题行打印完再输出，免得细节出现在标题前面
    if not st.get("repo") or ctx.refresh or "license" not in st["repo"]:
        r = gh_api(f"/repos/{q(owner)}/{q(repo)}")
        st["repo"] = {
            "owner": owner,
            "name": repo,
            "description": (r.get("description") or "").strip(),
            "default_branch": r.get("default_branch") or "main",
            "html_url": r.get("html_url") or f"https://github.com/{owner}/{repo}",
            "license": (r.get("license") or {}).get("spdx_id") or "",
        }
    spdx = st["repo"].get("license") or ""
    notes.append((f"许可证：{spdx}" if spdx else "许可证：仓库没有声明——收录前确认作者允许再分发",
                  not spdx))
    keep = ctx.keep(entry)
    asset_re = compile_pattern(entry.get("assetPattern") or r"[.]ipa$", "assetPattern")
    tag_re = compile_pattern(entry["tagPattern"], "tagPattern") if entry.get("tagPattern") else None
    releases = gh_api(f"/repos/{q(owner)}/{q(repo)}/releases?per_page={min(100, max(10, keep * 4))}")
    if not releases:
        raise SyncError(f"{owner}/{repo} 没有任何 GitHub Release（只打标签、只发源码包的仓库做不了源）")
    picked, seen = [], set()
    for rel in releases:
        if rel.get("draft") or (rel.get("prerelease") and not entry.get("prerelease")):
            continue
        tag = rel.get("tag_name") or ""
        if tag_re and not tag_re.search(tag):
            continue
        matched = [a for a in rel.get("assets") or [] if asset_re.search(a.get("name") or "")]
        if not matched:
            continue
        seen.update(str(a["id"]) for a in matched)
        if len(matched) > 1:
            names = ", ".join(a["name"] for a in matched)
            notes.append((f"Release {tag} 有多个匹配附件（{names}），取了第一个；用 --asset 写更精确的名字", True))
        if all(str(a["id"]) != str(matched[0]["id"]) for _, a in picked):
            picked.append((rel, matched[0]))
        if len(picked) >= keep:
            break
    if not picked:
        raise SyncError(f"{owner}/{repo} 最近 {len(releases)} 个 Release 里没有文件名匹配 "
                        f"/{asset_re.pattern}/ 的附件")

    entries = []
    for rel, asset in picked:
        aid = str(asset["id"])
        url = asset.get("browser_download_url") or ""
        if not is_https_url(url):
            raise SyncError(f"附件 {asset.get('name')} 的下载地址不是 https：{url!r}")
        cached = st["assets"].get(aid)
        if (cached and not ctx.refresh and cached.get("size") == asset.get("size")
                and cached.get("updatedAt") == (asset.get("updated_at") or "")):
            entries.append((cached, "缓存", None))
            continue
        ver, meta = fetch_and_analyze(url, ctx, expected_size=asset.get("size"))
        ver.update({
            "tag": rel.get("tag_name") or "",
            "assetName": asset.get("name") or "",
            "assetId": aid,
            "updatedAt": asset.get("updated_at") or "",
            "date": iso_z(rel.get("published_at") or rel.get("created_at") or now_z()),
            # 状态里存较全的文本，显示时截多长由渲染阶段按 maxNotes 决定，这样改配置不用重新下载
            "notes": release_notes_to_text(rel.get("body") or "", limit=6000),
            "releaseURL": rel.get("html_url") or "",
        })
        st["assets"][aid] = ver
        entries.append((ver, "下载", meta))

    # Release 列表按发布时间排；版本号都能解析成数字时改按版本号排，避免「后发的小版本」被当成最新
    if all(version_tuple(v["version"]) is not None for v, _, _ in entries):
        entries.sort(key=lambda e: (version_tuple(e[0]["version"]), e[0]["date"]), reverse=True)

    bundle = entries[0][0]["bundleIdentifier"]
    kept, seen_versions = [], set()
    for item in entries:
        v = item[0]
        if v["bundleIdentifier"] != bundle:
            warn(f"{owner}/{repo} 的 {v['tag']} 包名是 {v['bundleIdentifier']}，与最新版 {bundle} 不同，已跳过")
            continue
        if (v["version"], v["buildVersion"]) in seen_versions:
            continue
        seen_versions.add((v["version"], v["buildVersion"]))
        kept.append(item)
    for aid in list(st["assets"]):
        if aid not in seen:
            del st["assets"][aid]
    st["order"] = [item[0]["assetId"] for item in kept]
    if not BUNDLE_RE.match(bundle):
        # 后面的图标、镜像文件名都由包名拼成，而包名来自下载的包，所以在这里校验格式
        raise SyncError(f"{owner}/{repo} 包内的包名不合法：{bundle!r}")
    st["bundleIdentifier"] = bundle
    st["displayName"] = kept[0][0]["displayName"]
    st["entitlements"] = [k for k in (kept[0][0].get("entitlements") or []) if k not in SIGNER_OWNED_ENTITLEMENTS]
    st["entitlementsSource"] = "ipa" if st["entitlements"] else ""
    st["privacy"] = kept[0][0].get("privacy") or {}
    if ctx.cfg.get("mode", "direct") == "mirror":
        for v, _, _ in kept:
            ensure_mirrored(v, ctx)

    # 一次仓库扫描解决两件事：找高清图标；包里没有签名描述文件时，用仓库里的 entitlements 声明补权限。
    # 包内那张图一定是真图标，所以拿它当挑图标的基准；mirror 模式下版本已缓存时从本地包里再取一次。
    latest_ipa_icon = next((m["icon"] for _, s, m in kept if m and m.get("icon")), None)
    latest = kept[0][0]
    if latest_ipa_icon is None and latest.get("assetFile"):
        local = os.path.join(ctx.d, latest["assetFile"])
        if os.path.isfile(local):
            latest_ipa_icon = read_ipa(local)["icon"]
    if latest_ipa_icon is None:
        latest_ipa_icon = decode_icon(st.get("ipaIconB64"))
    if latest_ipa_icon is not None:
        st["ipaIconB64"] = encode_icon(latest_ipa_icon)  # 存进状态文件，以后重选图标不必重新下载
    need_scan = icon_needed(entry, st, ctx) or (not st["entitlements"] and not st.get("repoEntitlements"))
    scan = None
    if need_scan:
        hints = [repo.lower(), st["displayName"].lower().replace(" ", ""), bundle.rsplit(".", 1)[-1].lower()]
        try:
            scan = scan_repo(st["repo"]["owner"], st["repo"]["name"], st["repo"]["default_branch"], hints,
                             ctx, latest_ipa_icon, latest.get("iconAsset") or "")
        except (HttpError, UrlError) as e:
            notes.append((f"扫描仓库失败，图标与 entitlements 只能用包内信息：{e}", True))
            scan = None
    if scan and scan["entitlements"]:
        st["repoEntitlements"] = scan["entitlements"]
        st["repoEntitlementsFile"] = scan["entitlementsFile"]
    if not st["entitlements"] and st.get("repoEntitlements"):
        st["entitlements"] = st["repoEntitlements"]
        st["entitlementsSource"] = "repo:" + st.get("repoEntitlementsFile", "")
    icon_note = ensure_icon(entry, st, ctx, latest_ipa_icon, scan["icon"] if scan else None)

    ents = st["entitlements"]
    if ents and entry.get("appPermissions", "none") == "none":
        where = ("包内的签名描述文件" if st["entitlementsSource"] == "ipa"
                 else f"仓库的 {st.get('repoEntitlementsFile', '')} ")
        notes.append((f"{where}声明了 {len(ents)} 个权限（如 {describe_entitlements(ents[:3])}），"
                      f"默认没写进 appPermissions。上游说明里要求保留某个权限、或上游自己的源声明了权限时再打开："
                      f"add --repo {owner}/{repo} --replace --permissions auto", True))
    elif ents and entry.get("appPermissions") == "auto":
        notes.append((f"appPermissions 已写入 {len(ents)} 个权限：{describe_entitlements(ents)}", False))
    head = (kept[0][0].get("notes") or "")[:400].lower()
    if not entry.get("prerelease") and any(w in head for w in ("outdated", "已过时", "deprecated", "no longer maintained")):
        notes.append(("最新稳定版的说明里写着它已过时——把这告诉用户，问要不要改收预发布版"
                      "（add --replace --prerelease，必要时加 --tag）", True))

    lines = [f"{'最新' if i == 0 else '历史'} {v['version']} ({v['buildVersion']})  {human(v['size'])}  "
             f"[{status}]  {v['tag']}" for i, (v, status, _) in enumerate(kept)]
    print_app(f"✓ {owner}/{repo} → {entry.get('name') or st['displayName'] or bundle}（{bundle}）",
              notes, lines, icon_note)


def sync_url_app(entry, st, ctx):
    url = entry["url"]
    status, hdrs = http_probe(url)
    if status not in (200, 206):
        raise HttpError(f"{url} 返回 {status}", status=status)
    validators = {
        "etag": hdrs.get("ETag") or "",
        "lastModified": hdrs.get("Last-Modified") or "",
        "length": str(content_length(status, hdrs) or ""),
    }
    cur = st.get("current") or {}
    current = next((v for v in st["versions"] if v.get("sha256") == cur.get("sha256")), None)
    unchanged = (current is not None and any(validators.values()) and not ctx.refresh
                 and all(cur.get(k) == v for k, v in validators.items() if v))
    if unchanged:
        label, fresh_meta = "缓存", None
    else:
        ver, fresh_meta = fetch_and_analyze(
            url, ctx, expected_size=int(validators["length"]) if validators["length"] else None)
        ver["date"] = iso_z(validators["lastModified"]) if validators["lastModified"] else now_z()
        ver["notes"] = ""
        old = next((v for v in st["versions"] if v.get("sha256") == ver["sha256"]), None)
        if old:
            ver["date"] = old["date"]  # 同一份内容以前见过，沿用当时记下的日期
            st["versions"].remove(old)
        st["versions"].insert(0, ver)
        st["current"] = dict(validators, sha256=ver["sha256"])
        label = "下载"
    st["versions"].sort(key=lambda v: v["date"], reverse=True)
    del st["versions"][ctx.keep(entry):]
    latest = st["versions"][0]
    if not BUNDLE_RE.match(latest["bundleIdentifier"]):
        raise SyncError(f"包内的包名不合法：{latest['bundleIdentifier']!r}")
    st["bundleIdentifier"] = latest["bundleIdentifier"]
    st["displayName"] = latest["displayName"]
    st["entitlements"] = [k for k in (latest.get("entitlements") or []) if k not in SIGNER_OWNED_ENTITLEMENTS]
    st["privacy"] = latest.get("privacy") or {}
    if ctx.cfg.get("mode", "direct") == "mirror":
        for v in st["versions"]:
            ensure_mirrored(v, ctx)
    ipa_icon = fresh_meta["icon"] if fresh_meta else decode_icon(st.get("ipaIconB64"))
    if ipa_icon is not None:
        st["ipaIconB64"] = encode_icon(ipa_icon)
    icon_note = ensure_icon(entry, st, ctx, ipa_icon, None)

    lines = [f"{'最新' if i == 0 else '历史'} {v['version']} ({v['buildVersion']})  {human(v['size'])}  "
             f"[{'缓存' if i or label == '缓存' else '下载'}]" for i, v in enumerate(st["versions"])]
    print_app(f"✓ {url} → {entry.get('name') or st['displayName'] or st['bundleIdentifier']}"
              f"（{st['bundleIdentifier']}）", [], lines, icon_note)


# ---------------------------------------------------------------- 子命令

def cmd_init(a):
    d = os.path.abspath(os.path.expanduser(a.dir))
    os.makedirs(d, exist_ok=True)
    path = os.path.join(d, CONFIG_NAME)
    if os.path.exists(path) and not a.force:
        raise UserError(f"{path} 已存在；要重建请加 --force（会覆盖现有配置）")
    base = a.base_url.strip().rstrip("/")
    check_url(base + "/" + MANIFEST_NAME, require_https=True, what="--base-url")
    if urllib.parse.urlsplit(base).query or urllib.parse.urlsplit(base).fragment:
        raise UserError("--base-url 只能是目录地址，不能带查询串或锚点")
    cfg = {
        "source": {
            "name": a.name.strip(),
            "identifier": (a.identifier or "").strip() or identifier_from_url(base),
            "subtitle": "",
            "description": "",
            "website": "",
            "iconFile": "",
            "tintColor": "",
        },
        "baseURL": base,
        "mode": a.mode,
        "keepVersions": 3,
        "sha256": True,
        "downloadProxy": "",
        "apps": [],
    }
    write_json(path, cfg)
    gitignore = os.path.join(d, ".gitignore")
    if not os.path.exists(gitignore):
        with open(gitignore, "w", encoding="utf-8") as fh:
            fh.write(f"{STATE_NAME}\n{TMP_DIRNAME}/\n*.part\n*.tmp\n")
    info(f"已新建源项目：{path}")
    info(f"  源名：{cfg['source']['name']}   标识：{cfg['source']['identifier']}   模式：{a.mode}")
    info(f"  部署后的源地址：{base}/{MANIFEST_NAME}")
    info("下一步：用 add 添加 App，再用 sync 生成 apps.json")
    return EXIT_OK


def cmd_add(a):
    d = absdir(a.dir)
    cfg = load_config(d)
    entry = {}
    if a.repo:
        repo = a.repo.strip().strip("/")
        if not re.fullmatch(r"[A-Za-z0-9_.-]+/[A-Za-z0-9_.-]+", repo):
            raise UserError(f"--repo 要写成 owner/repo，收到：{a.repo}")
        entry["repo"] = repo
    else:
        check_url(a.url, require_https=True, what="--url")
        entry["url"] = a.url.strip()
    if a.asset:
        compile_pattern(a.asset, "--asset")
        entry["assetPattern"] = a.asset
    if a.tag:
        compile_pattern(a.tag, "--tag")
        entry["tagPattern"] = a.tag
    if a.prerelease:
        entry["prerelease"] = True
    for arg, key in (("name", "name"), ("developer", "developerName"), ("subtitle", "subtitle"),
                     ("description", "localizedDescription"), ("category", "category")):
        value = getattr(a, arg)
        if value:
            entry[key] = value
    if a.tint:
        entry["tintColor"] = norm_tint(a.tint)
    if a.icon_file:
        entry["iconFile"] = a.icon_file
    if a.icon_url:
        check_url(a.icon_url, require_https=True, what="--icon-url")
        entry["iconURL"] = a.icon_url
    if a.screenshot:
        for shot in a.screenshot:
            if not is_https_url(shot):
                raise UserError(f"截图地址必须是 https：{shot}")
        entry["screenshotURLs"] = list(a.screenshot)
    if a.permissions:
        entry["appPermissions"] = a.permissions
    if a.keep:
        entry["keepVersions"] = max(1, a.keep)
    for arg, key in (("min_os", "minOSVersion"), ("max_os", "maxOSVersion")):
        value = getattr(a, arg)
        if value:
            if not re.fullmatch(r"[0-9]+(?:[.][0-9]+){0,2}", value):
                raise UserError(f"--{arg.replace('_', '-')} 要写成 26.0 这样的版本号，收到：{value}")
            entry[key] = value

    # 同仓库多条：tag / asset 不同就是两条不同的 App；带 --replace 时按仓库（或直链）覆盖已有那条
    patterns = (entry.get("tagPattern"), entry.get("assetPattern"))
    key = key_of(entry, cfg)
    idx = next((i for i, old in enumerate(cfg["apps"]) if key_of(old, cfg) == key), None)
    if idx is not None and (a.replace or patterns == (cfg["apps"][idx].get("tagPattern"),
                                                     cfg["apps"][idx].get("assetPattern"))):
        if not a.replace:
            raise UserError(f"{key} 已经在源里；要改它的设置请加 --replace")
        merged = dict(cfg["apps"][idx])
        merged.update(entry)
        cfg["apps"][idx] = merged
    else:
        cfg["apps"].append(entry)
    validate_config(cfg)
    write_json(os.path.join(d, CONFIG_NAME), cfg)
    info(f"已记录 {key}（共 {len(cfg['apps'])} 个 App）。运行 sync 拉取 Release 并生成清单")
    return EXIT_OK


def cmd_remove(a):
    d = absdir(a.dir)
    cfg = load_config(d)
    state = load_state(d)
    target = (a.repo or a.url or "").strip().lower()
    bundle = (a.bundle_id or "").strip().lower()
    hits = [e for e in cfg["apps"]
            if (target and (e.get("repo", "").lower() == target or e.get("url", "").lower() == target))
            or (bundle and (state["apps"].get(key_of(e, cfg)) or {}).get("bundleIdentifier", "").lower() == bundle)]
    if not hits:
        raise UserError("没找到要移除的 App")
    if len(hits) > 1:
        raise UserError("匹配到多个 App，请写得更具体一些")
    entry = hits[0]
    key = key_of(entry, cfg)
    st = state["apps"].pop(key, {})
    cfg["apps"].remove(entry)

    removed = []
    generated = []
    if (st.get("icon") or {}).get("file"):
        generated.append(st["icon"]["file"])
    generated += [v["assetFile"] for v in ordered_versions(st) if v.get("assetFile")]
    for rel in generated:
        p = os.path.join(d, rel)
        if os.path.isfile(p):
            os.remove(p)
            removed.append(rel)

    write_json(os.path.join(d, CONFIG_NAME), cfg)
    write_json(os.path.join(d, STATE_NAME), state)
    manifest = render(cfg, state)
    write_json(os.path.join(d, MANIFEST_NAME), manifest)
    info(f"已移除 {key}，清单已重写（剩 {len(manifest['apps'])} 个 App）"
         + (f"；同时删除了生成文件：{', '.join(removed)}" if removed else ""))
    return EXIT_OK


def list_orphans(d, cfg, manifest):
    """ipa/ 和 icons/ 里已经不被清单引用的生成文件。只看这两个由脚本管理的目录，别的一概不碰。"""
    base = cfg["baseURL"] + "/"
    refs = set()
    urls = [manifest.get("iconURL")]
    for app in manifest.get("apps") or []:
        urls.append(app.get("iconURL"))
        urls += app.get("screenshotURLs") or []
        urls += [v.get("downloadURL") for v in app.get("versions") or []]
    for url in urls:
        if url and url.startswith(base):
            refs.add(urllib.parse.unquote(url[len(base):]))
    orphans = []
    for sub in ("ipa", "icons"):
        root = os.path.join(d, sub)
        if os.path.isdir(root):
            orphans += [posixpath.join(sub, name) for name in sorted(os.listdir(root))
                        if os.path.isfile(os.path.join(root, name))
                        and posixpath.join(sub, name) not in refs]
    return orphans


def local_path_for(d, base, url):
    """把清单里指向自己站点的地址映射回项目目录里的文件。地址想在目录外落脚时返回 None（不碰）。"""
    if not (base and url.startswith(base + "/")):
        return None
    rel = urllib.parse.unquote(url[len(base) + 1:])
    if not rel or rel.startswith("/") or ".." in rel.split("/") or "\\" in rel:
        return None
    full = os.path.normpath(os.path.join(d, rel))
    root = os.path.normpath(d)
    return full if (full == root or full.startswith(root + os.sep)) else None


def cmd_sync(a):
    d = absdir(a.dir)
    cfg = load_config(d)
    state = load_state(d)
    check_url(cfg["baseURL"] + "/" + MANIFEST_NAME, require_https=True, what="baseURL")
    known = {key_of(e, cfg) for e in cfg["apps"]}
    for key in list(state["apps"]):
        if key not in known:
            del state["apps"][key]
    selected = [e for e in cfg["apps"] if not a.app
                or a.app.lower() in (e.get("repo", "").lower(), e.get("url", "").lower(), key_of(e, cfg))]
    if not selected:
        raise UserError(f"源里没有叫 {a.app} 的 App")

    ctx = Ctx(d, cfg, a)
    shutil.rmtree(ctx.tmp, ignore_errors=True)
    os.makedirs(ctx.tmp)
    failures = []
    try:
        for entry in selected:
            st = state["apps"].setdefault(key_of(entry, cfg), {"assets": {}, "versions": []})
            try:
                if entry.get("repo"):
                    sync_repo_app(entry, st, ctx)
                else:
                    sync_url_app(entry, st, ctx)
            except (HttpError, SyncError, OSError) as e:
                failures.append((key_of(entry, cfg), str(e)))
            except Exception as e:  # 没预料到的错误：不让一个 App 拖垮整次同步，但一定报告出来
                failures.append((key_of(entry, cfg), f"内部错误 {type(e).__name__}：{e}"))
    finally:
        shutil.rmtree(ctx.tmp, ignore_errors=True)

    ensure_source_icon(cfg, state, ctx)
    manifest = render(cfg, state)
    problems = lint_manifest(manifest)
    if problems:
        for p in problems:
            info(f"✗ {p}")
        raise UserError("生成的清单没通过校验，apps.json 没有写入")
    write_json(os.path.join(d, MANIFEST_NAME), manifest)
    write_json(os.path.join(d, STATE_NAME), state)

    orphans = list_orphans(d, cfg, manifest)
    if orphans:
        if a.prune:
            for rel in orphans:
                os.remove(os.path.join(d, rel))
            info(f"已清理 {len(orphans)} 个不再被清单引用的生成文件：{', '.join(orphans)}")
        else:
            warn(f"有 {len(orphans)} 个生成文件已不再被清单引用（改过保留版本数，或上游换了版本）："
                 f"{', '.join(orphans)}。确认不需要后用 sync --prune 删除")

    for key, reason in failures:
        had_data = bool(ordered_versions(state["apps"].get(key) or {}))
        warn(f"{key} 同步失败：{reason}"
             + ("（清单里沿用了上次成功的数据）" if had_data else "（这个 App 没进清单）"))
    n_versions = sum(len(x["versions"]) for x in manifest["apps"])
    mirror = cfg.get("mode", "direct") == "mirror"
    info(f"已写入 {os.path.join(d, MANIFEST_NAME)}：{len(manifest['apps'])} 个 App，{n_versions} 个版本")
    info(f"源地址：{cfg['baseURL']}/{MANIFEST_NAME}")
    info("需要部署的文件：" + ("apps.json、icons/、ipa/" if mirror
                          else "apps.json、icons/（IPA 直接指向 GitHub Release，不用上传）"))
    if mirror:
        big = [v for x in manifest["apps"] for v in x["versions"] if v["size"] > 100 * 1024 * 1024]
        if big:
            warn("有超过 100MB 的 IPA：GitHub Pages 传不了这么大的单个文件，改用 direct 模式或对象存储")
    if not failures:
        info("部署后运行 check --url <源地址> 做最后确认")
    return EXIT_PARTIAL if failures else EXIT_OK


def cmd_check(a):
    local_root = None  # 用 --dir 检查时记下项目目录：指向自己站点的地址改为核对本地文件
    if a.url:
        check_url(a.url, require_https=True, what="--url")
        _, _, body = http(a.url, headers={"Accept": "application/json", "Cache-Control": "no-cache"})
        try:
            manifest = json.loads(body.decode("utf-8"))
        except (ValueError, UnicodeDecodeError):
            raise UserError(f"{a.url} 返回的不是 JSON") from None
        info(f"清单来源：{a.url}")
    else:
        local_root = absdir(a.dir)
        path = os.path.join(local_root, MANIFEST_NAME)
        if not os.path.isfile(path):
            raise UserError(f"{path} 不存在：先运行 sync")
        manifest = read_json(path, "清单")
        info(f"清单来源：{path}")

    problems = lint_manifest(manifest)
    for p in problems:
        info(f"✗ {p}")
    if not problems:
        info(f"规则校验通过：{len(manifest.get('apps') or [])} 个 App")

    # 部署前就能确认「文件齐不齐、大小对不对」：清单里指向自己站点的地址，直接核对项目目录里的本地文件
    base = ""
    if local_root and os.path.isfile(os.path.join(local_root, CONFIG_NAME)):
        base = str(read_json(os.path.join(local_root, CONFIG_NAME), "配置").get("baseURL") or "").rstrip("/")

    targets = {}  # 地址 -> {"size": 清单里的字节数, "sha": 清单里的 sha256, "labels": [说明]}
    def add_target(url, size=None, sha=None, label=""):
        if url:
            targets.setdefault(url, {"size": size, "sha": sha, "labels": []})["labels"].append(label)

    add_target(manifest.get("iconURL"), label="源图标")
    for app in manifest.get("apps") or []:
        add_target(app.get("iconURL"), label=f"{app.get('name')} 的图标")
        for shot in app.get("screenshotURLs") or []:
            add_target(shot, label=f"{app.get('name')} 的截图")
        for v in app.get("versions") or []:
            add_target(v.get("downloadURL"), v.get("size"), v.get("sha256"), f"{app.get('name')} {v.get('version')}")

    warnings = 0
    checked_local = 0
    for url, t in targets.items():
        label, size = t["labels"][0], t["size"]
        local = local_path_for(local_root, base, url) if local_root else None
        if local is not None:
            checked_local += 1
            rel = os.path.relpath(local, local_root)
            if not os.path.isfile(local):
                info(f"✗ {label}：项目里缺少本地文件 {rel}")
                problems.append(url)
            elif size is not None and os.path.getsize(local) != size:
                info(f"✗ {label}：本地文件 {rel} 是 {os.path.getsize(local)} 字节，清单写 {size} 字节")
                problems.append(url)
            elif a.verify_hash and t["sha"] and sha256_file(local) != t["sha"]:
                info(f"✗ {label}：本地文件 {rel} 的 sha256 与清单不一致")
                problems.append(url)
            else:
                note = (f"{size} 字节与清单一致" if size is not None else human(os.path.getsize(local)))
                info(f"✓ {label}：本地文件 {rel} 就位（{note}）")
            continue
        try:
            status, hdrs = http_probe(url)
            length = content_length(status, hdrs)
        except (HttpError, UrlError) as e:
            info(f"✗ {label}：{e}")
            problems.append(url)
            continue
        if status not in (200, 206):
            info(f"✗ {label}：返回 {status}")
            problems.append(url)
        elif size is not None and length is None:
            info(f"! {label}：{status}，服务器没给长度，无法核对 {size} 字节")
            warnings += 1
        elif size is not None and length != size:
            info(f"✗ {label}：清单写 {size} 字节，实际 {length} 字节")
            problems.append(url)
        else:
            detail = f"长度 {length} 字节与清单一致" if size is not None else (
                f"{human(length)}" if length else "")
            info(f"✓ {label}：{status}" + (f"，{detail}" if detail else ""))

    if a.verify_hash:
        tmpdir = tempfile.mkdtemp(prefix="ipa-source-check-")
        try:
            for app in manifest.get("apps") or []:
                for v in app.get("versions") or []:
                    # 本地文件已经在上面核对过 sha256 的，不再下载一遍
                    if not v.get("sha256") or (local_path_for(local_root, base, v.get("downloadURL", "")) is not None):
                        continue
                    tmp = os.path.join(tmpdir, "dl")
                    try:
                        _, digest = download(v["downloadURL"], tmp, expected_size=v.get("size"))
                    except (HttpError, UrlError, SyncError) as e:
                        info(f"✗ {app.get('name')} {v.get('version')}：{e}")
                        problems.append(v["downloadURL"])
                        continue
                    finally:
                        if os.path.exists(tmp):
                            os.remove(tmp)
                    if digest == v["sha256"]:
                        info(f"✓ {app.get('name')} {v.get('version')}：sha256 一致")
                    else:
                        info(f"✗ {app.get('name')} {v.get('version')}：sha256 不一致（清单 {v['sha256'][:12]}…，实际 {digest[:12]}…）")
                        problems.append(v["downloadURL"])
        finally:
            shutil.rmtree(tmpdir, ignore_errors=True)

    info(f"检查完成：{'全部通过' if not problems else f'{len(problems)} 处失败'}"
         + (f"，{warnings} 处提醒" if warnings else ""))
    if checked_local:
        info(f"其中 {checked_local} 项核对的是项目目录里的本地文件；"
             f"部署后再运行 check --url <源地址> 复核线上地址")
    return EXIT_PARTIAL if problems else EXIT_OK


def cmd_inspect(a):
    path = os.path.abspath(os.path.expanduser(a.ipa))
    if not os.path.isfile(path):
        raise UserError(f"文件不存在：{path}")
    meta = read_ipa(path)
    result = {
        "file": path,
        "size": os.path.getsize(path),
        "sha256": sha256_file(path),
        "bundleIdentifier": meta["bundleIdentifier"],
        "version": meta["version"],
        "buildVersion": meta["buildVersion"],
        "displayName": meta["displayName"],
        "minOSVersion": meta["minOSVersion"],
        "platform": meta["platform"],
        "sdk": meta["sdk"],
        "privacy": meta["privacy"],
        "entitlements": meta["entitlements"],
        "icon": {"name": meta["iconName"], "size": meta["iconSize"]},
        "warnings": meta["warnings"],
    }
    if a.extract_icon:
        if not meta["icon"]:
            raise UserError("包内没有可提取的 PNG 图标（可能只打进了 Assets.car）")
        dest = os.path.abspath(os.path.expanduser(a.extract_icon))
        os.makedirs(os.path.dirname(dest), exist_ok=True)
        with open(dest, "wb") as fh:
            fh.write(meta["icon"])
        info(f"图标已提取到 {dest}（{meta['iconSize'][0]}×{meta['iconSize'][1]}）")
    if a.json:
        info(json.dumps(result, ensure_ascii=False, indent=2))
        return EXIT_OK
    info(f"文件：{os.path.basename(path)}（{result['size']} 字节，{human(result['size'])}）")
    info(f"包名：{meta['bundleIdentifier']}")
    info(f"版本：{meta['version']}（build {meta['buildVersion']}）")
    info(f"名称：{meta['displayName'] or '（未声明）'}")
    info(f"最低系统：{meta['minOSVersion'] or '（未声明）'}   SDK：{meta['sdk'] or '（未知）'}")
    info(f"SHA-256：{result['sha256']}")
    icon = f"{meta['iconName']} {meta['iconSize'][0]}×{meta['iconSize'][1]}" if meta["iconSize"] else "无"
    info(f"包内图标：{icon}")
    info(f"隐私权限（{len(meta['privacy'])} 项）：{', '.join(sorted(meta['privacy'])) or '无'}")
    info(f"Entitlements（{len(meta['entitlements'])} 项）：{describe_entitlements(meta['entitlements']) or '无'}")
    for w in meta["warnings"]:
        warn(w)
    return EXIT_OK


def cmd_doctor(a):
    info(f"Python {sys.version.split()[0]}（需要 3.9+）")
    info("图标比对（sips）：" + ("可用，在 macOS 上会拿包内图标校验仓库里的候选图" if shutil.which("sips")
                            else "不可用，挑图标只能按路径猜；装了 Xcode 命令行工具后可用"))
    token, source = github_token()
    if source == "环境变量":
        info(f"GitHub 令牌：来自环境变量 {TOKEN_ENV}")
    elif source == "gh CLI":
        info("GitHub 令牌：来自 gh CLI 的登录凭证（脚本对 GitHub 只发只读的 GET / HEAD 请求）")
    else:
        info(f"GitHub 令牌：没有——GitHub API 限额 60 次/小时，经代理上网时按出口 IP 计算、常被别人用光；"
             f"export {TOKEN_ENV}=$(gh auth token) 可提到 5000")
    try:
        core = gh_api("/rate_limit").get("resources", {}).get("core", {})
        info(f"GitHub API：连通，核心限额剩余 {core.get('remaining')}/{core.get('limit')}")
    except (HttpError, UrlError) as e:
        info(f"GitHub API：不可用——{e}")
    if os.environ.get(SKIP_DNS_ENV) == "1":
        info(f"地址校验：已关闭 DNS 解析校验（{SKIP_DNS_ENV}=1）")
    else:
        try:
            check_url("https://example.com/", what="探测地址")
            info("地址校验：严格模式")
        except UrlError as e:
            info(f"地址校验：严格模式，但本机域名都解析到保留地址（fake-ip 代理）。"
                 f"GitHub 以外的地址会被拒绝，需要时设置 {SKIP_DNS_ENV}=1。详情：{e}")
    return EXIT_OK


def build_parser():
    p = argparse.ArgumentParser(
        prog="ipa_source.py",
        description="把 GitHub Release 里的 IPA 做成 SideStore / LiveContainer / AltStore 能添加的源")
    p.add_argument("--version", action="version", version=f"%(prog)s {VERSION}")
    sub = p.add_subparsers(dest="cmd", required=True)

    def with_dir(sp):
        sp.add_argument("--dir", default=".", help="源项目目录（默认：当前目录）")

    s = sub.add_parser("init", help="新建源项目")
    with_dir(s)
    s.add_argument("--name", required=True, help="源的名字，如「我的源」")
    s.add_argument("--base-url", required=True, help="部署后存放 apps.json 的 https 目录地址")
    s.add_argument("--identifier", help="源标识，默认由 --base-url 反写得到")
    s.add_argument("--mode", choices=("direct", "mirror"), default="direct",
                   help="direct：IPA 直接用 GitHub 的地址；mirror：把 IPA 也复制进项目一起部署")
    s.add_argument("--force", action="store_true", help="覆盖已存在的 source.config.json")
    s.set_defaults(func=cmd_init)

    s = sub.add_parser("add", help="添加一个 App")
    with_dir(s)
    g = s.add_mutually_exclusive_group(required=True)
    g.add_argument("--repo", help="GitHub 仓库，形如 owner/repo（从它的 Release 取 IPA）")
    g.add_argument("--url", help="IPA 的 https 直链")
    s.add_argument("--asset", help="Release 附件文件名的正则，默认匹配以 .ipa 结尾的")
    s.add_argument("--tag", help="只收 tag 名匹配这个正则的 Release")
    s.add_argument("--prerelease", action="store_true", help="预发布版也收")
    s.add_argument("--name", help="显示名（默认用包内 CFBundleDisplayName）")
    s.add_argument("--developer", help="开发者名（默认用仓库 owner）")
    s.add_argument("--subtitle")
    s.add_argument("--description", help="App 介绍（默认用仓库简介）")
    s.add_argument("--tint", help="主题色 #RRGGBB")
    s.add_argument("--category", help="分类，如 utilities / entertainment / developer")
    g = s.add_mutually_exclusive_group()
    g.add_argument("--icon-file", help="本地 PNG 图标，会被复制进 icons/")
    g.add_argument("--icon-url", help="已托管的 https 图标地址")
    s.add_argument("--screenshot", action="append", help="截图地址，可重复")
    s.add_argument("--permissions", choices=("none", "auto"),
                   help="auto：把包内的 entitlements 与隐私说明写进 appPermissions（SideStore 重签时需要）")
    s.add_argument("--keep", type=int, help="这个 App 保留几个历史版本")
    s.add_argument("--min-os", help="覆盖最低系统版本，如 26.0（默认读包内的 MinimumOSVersion）")
    s.add_argument("--max-os", help="最高可用系统版本（含），如 27.2；包里没有这项，只能在这里写")
    s.add_argument("--replace", action="store_true", help="已存在时用新设置覆盖")
    s.set_defaults(func=cmd_add)

    s = sub.add_parser("remove", help="移除一个 App")
    with_dir(s)
    g = s.add_mutually_exclusive_group(required=True)
    g.add_argument("--repo")
    g.add_argument("--url")
    g.add_argument("--bundle-id")
    s.set_defaults(func=cmd_remove)

    s = sub.add_parser("sync", help="拉取 Release、解析 IPA、生成 apps.json 与图标")
    with_dir(s)
    s.add_argument("--app", help="只同步这一个 App（repo 或 url）")
    s.add_argument("--refresh", action="store_true", help="忽略缓存，全部重新下载并重找图标")
    s.add_argument("--refresh-icons", action="store_true", help="只重新找图标")
    s.add_argument("--prune", action="store_true",
                   help="删除 ipa/ 和 icons/ 里已不再被清单引用的生成文件（不删别的东西）")
    s.set_defaults(func=cmd_sync)

    s = sub.add_parser("check", help="校验清单规则，并确认每个地址 200 且大小一致")
    g = s.add_mutually_exclusive_group()
    g.add_argument("--dir", default=".", help="检查本地项目目录里的 apps.json")
    g.add_argument("--url", help="检查已部署的清单地址")
    s.add_argument("--verify-hash", action="store_true", help="把 IPA 下载回来核对 sha256（慢）")
    s.set_defaults(func=cmd_check)

    s = sub.add_parser("inspect", help="读取本地 IPA 的元数据")
    s.add_argument("ipa", help="IPA 文件路径")
    s.add_argument("--json", action="store_true", help="以 JSON 输出")
    s.add_argument("--extract-icon", help="把包内最大的图标 PNG 存到这个路径")
    s.set_defaults(func=cmd_inspect)

    s = sub.add_parser("doctor", help="环境自检")
    s.set_defaults(func=cmd_doctor)
    return p


def main(argv=None):
    args = build_parser().parse_args(argv)
    for stream in (sys.stdout, sys.stderr):
        if hasattr(stream, "reconfigure"):
            stream.reconfigure(errors="replace")
    try:
        return args.func(args)
    except (UserError, HttpError) as e:
        print(f"错误：{e}", file=sys.stderr)
        return EXIT_USAGE
    except KeyboardInterrupt:
        return 130


if __name__ == "__main__":
    sys.exit(main())
