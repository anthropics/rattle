#!/usr/bin/env bash
# 可选集成测试，需要本机已安装 dsh。每种安装方式使用独立的 profile 目录。
set -euo pipefail

root="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
tmp="$(mktemp -d)"
trap 'rm -rf "$tmp"' EXIT
export npm_config_offline=true

mkdir -p "$tmp/plugin"
cp -R "$root"/{package.json,*.js,*.yml,*.svg,docs,lib,locale,market,scripts,skills,README*.md} "$tmp/plugin/"
cd "$tmp"
bash plugin/scripts/pack-offline.sh
cp plugin/dist/*.tgz "local package.tgz"

check_install() {
  local profile="$1"
  shift
  bash plugin/scripts/install-offline.sh "$@"
  dsh plugin --profile "$profile" peers check
  dsh "$profile" --dump-config > config.yml
  grep -q 'id: dsh-rattle' config.yml
  cmp plugin/index.js "$DSH_HOME/profiles/$profile/node_modules/@xiaohuangbo/dsh-rattle/index.js"
}

DSH_HOME="$tmp/default" check_install web
DSH_HOME="$tmp/explicit" check_install tui --profile tui "local package.tgz"
DSH_HOME="$tmp/directory" check_install web --dir
