#!/bin/bash
# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0

# Runs checked.sh on a made-up step, whose output is a folder of two files.
set -euo pipefail

script=$(realpath bazel/checked.sh)
cd "$(mktemp -d)"
mkdir bin checked
echo compiler > rattle
echo source > lib.rt
echo lib.rt > inputs
echo bin/out > outputs

# run MODE COMMAND ARGUMENT..
run() {
  rm -rf bin/out
  bash "$script" "$1" bin "" rattle inputs outputs "$2" checked "${@:3}" 2> errors
}

# refuses MESSAGE MODE COMMAND ARGUMENT..
refuses() {
  ! run "${@:2}" && grep -qF "$1" errors || { echo "should say: $1"; cat errors; exit 1; }
}

two_files='mkdir bin/out; echo a > bin/out/a; echo b > bin/out/b'
run record "$two_files; touch checked/extra.tar" step
entry=$(echo checked/*)
[ -f "$entry" ]
run take false step
[ "$(cat bin/out/*)" = $'a\nb' ]
refuses 'has no' take false another
refuses "another's hash" take false BIN/x

# planted TAR_OPTION..: the entry has these members too.
planted() {
  cp whole "$entry"
  tar --absolute-names -rf "$entry" "$@"
  refuses 'a link' take false step
