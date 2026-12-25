#!/usr/bin/env bash
# 离线 / 内网安装。默认使用 web profile 和 dist/ 中最新的 tgz。
# 用法：
#   bash scripts/install-offline.sh
#   bash scripts/install-offline.sh --profile tui path/to/pkg.tgz
#   bash scripts/install-offline.sh --dir
set -euo pipefail

ROOT="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
PROFILE=web
TARGET=""

while (( $# )); do
  case "$1" in
    --profile)
      if [[ -z "${2:-}" || "$2" == -* ]]; then
        echo "!! --profile 需要配置名称，例如 web 或 tui" >&2
        exit 2
      fi
      PROFILE="$2"
      shift 2
      continue
      ;;
    -h|--help) sed -n '2,6p' "${BASH_SOURCE[0]}"; exit 0 ;;
    --dir) candidate="$ROOT" ;;
    -*) echo "!! 未知参数：$1" >&2; exit 2 ;;
    /*) candidate="$1" ;;
    *) candidate="$PWD/$1" ;;
  esac
  if [[ -n "$TARGET" ]]; then
    echo "!! 只能指定一个 tgz 或 --dir" >&2
    exit 2
  fi
  TARGET="$candidate"
  shift
done

# dsh 在 profile 目录运行 pnpm，传入绝对路径以免解析到错误的目录。
if [[ -z "$TARGET" ]]; then
  for file in "$ROOT"/dist/*.tgz; do
    if [[ -f "$file" && ( -z "$TARGET" || "$file" -nt "$TARGET" ) ]]; then
      TARGET="$file"
    fi
  done
fi

if [[ -z "$TARGET" || ! -e "$TARGET" ]]; then
  echo "!! 找不到安装目标；先运行 npm run pack:offline，或传入 tgz 路径 / --dir" >&2
  exit 1
fi

if command -v dsh >/dev/null 2>&1; then
  printf '==> dsh plugin --profile %q add %q\n' "$PROFILE" "$TARGET"
  dsh plugin --profile "$PROFILE" add "$TARGET"
else
  echo "==> 未找到 dsh 命令。请在网页 Plugins → Add plugin 里选择："
  echo "    $TARGET"
fi
