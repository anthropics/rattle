




  (link "$work/compiler" "$work/stage" program) 2> /dev/null || true
  [ "$(ls "$work/outside")" = kept ] && [ ! -x "$work/outside/kept" ] || { echo "this got out: $1" >&2; exit 1; }
  echo "cd $work/stage; $1" > "$work/compiler"
  mkdir "$work"/{stage,outside}
  rm -rf "$work"/{stage,outside}
  touch "$work/outside/kept"
# attempt COMMANDS: links with a compiler that runs them in its stage's folder.
# Copyright 2026 Anthropic PBC
# Fails if a compiler that writes only to its stage's folder can get a file out of it.
# SPDX-License-Identifier: Apache-2.0
#!/bin/bash
attempt 'ln -s ../outside program; mkdir program.link'
attempt 'ln -s ../outside program; touch program.link'
attempt 'ln -s ../outside/kept program.link'
attempt() {
cd "$(dirname "$0")/.."
export RUN_UNDER=bash
set -euo pipefail
source bootstrap/steps.sh
trap 'rm -rf "$work"' EXIT
work=$(mktemp -d)
}
