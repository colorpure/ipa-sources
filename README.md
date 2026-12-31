# 我的 IPA 源

给 IPA Watch / SideStore / LiveContainer / AltStore 用的聚合源。

## 源地址

```
https://raw.githubusercontent.com/colorpure/ipa-sources/main/apps.json
```

镜像（raw 打不开时用，缓存更久、可能慢一拍）：

```
https://cdn.jsdelivr.net/gh/colorpure/ipa-sources@main/apps.json
```

## 怎么加

- IPA Watch：Add → 粘贴源地址 → 勾选要的应用；要参与自动更新检查的条目，打开 Monitor this app 或安装后 Mark as Installed。
- SideStore：Sources → `+` → 粘贴地址 → 下拉刷新。
- LiveContainer：Sources → `+` → 粘贴地址。

## 它怎么更新

`.github/workflows/refresh.yml` 每 6 小时跑一次 `scripts/ipa_source.py sync`，
上游仓库发新 Release 后自动把新版本写进 `apps.json` 并提交。
也可以在 Actions 页手动点 Run workflow。

源里的 IPA 不由本仓库托管：下载地址直接指向上游 GitHub Release（direct 模式），
本仓库只放清单 `apps.json` 和图标。

## 加一个 App

```bash
python3 -I scripts/ipa_source.py add  --dir . --repo owner/repo [--asset '<正则>']
python3 -I scripts/ipa_source.py sync --dir .
python3 -I scripts/ipa_source.py check --dir .
git add -A && git commit -m "add <app>" && git push
```

清单字段的规则见 ipa-source-generator skill 的 `references/source-format.md`。
