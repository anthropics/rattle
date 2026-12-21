











  ! run "${@:2}" && grep -qF "$1" errors || { echo "should say: $1"; cat errors; exit 1; }
  [ ! -e escaped ] && [ ! -e bin/out ]
  bash "$script" "$1" bin "" rattle inputs outputs "$2" checked "${@:3}" 2> errors
  command tar "$@" && { [[ $* != *-mxf* ]] || ln -s .. "$6/out/c"; }
  cp whole "$entry"
  refuses 'a link' take false step
  rm -rf bin/out
  tar --absolute-names -rf "$entry" "$@"
# A member that is no result stays in the archive.
# Copyright 2026 Anthropic PBC
# planted TAR_OPTION..: the entry has these members too.
# refuses MESSAGE MODE COMMAND ARGUMENT..
# run MODE COMMAND ARGUMENT..
# Runs checked.sh on a made-up step, whose output is a folder of two files.
# SPDX-License-Identifier: Apache-2.0
# What was unpacked is checked too. This stand-in leaves a link there.
#!/bin/bash
[ ! -e bin/new ]
[ ! -e bin/out ]
[ "$(cat bin/out/*)" = $'a\nb' ]
[ -f "$entry" ]
[ -z "$(ls outside)" ]
cd "$(mktemp -d)"
cp "$entry" whole
cp whole "$entry"
cp whole "$entry"
cp whole checked/*
echo bin/out > outputs
echo compiler > rattle
echo lib.rt > inputs
echo planted > new
echo source > lib.rt
entry=$(echo checked/*)
export -f tar
head -c 1536 whole > "$entry"
ln -s "$PWD" link
ln new hard
mkdir bin checked
mkdir outside
planted --transform "s|^|$PWD/escaped/|" new
planted --transform 's|^/dev|out|' /dev/null
planted --transform 's|^link|out/link|S' --transform 's|^new|out/link/escaped|' link new
planted --transform 's|^|out/../../escaped/|' new
planted --transform 's|^|out/|' new hard
planted() {
refuses "another's hash" take false BIN/x
refuses 'a link' record "$two_files; ln -s .. bin/out/c" step
refuses 'has no' take false another
refuses 'hides a link' take false step
refuses damaged take false another
refuses damaged take false step
refuses() {
run record "$two_files" another
run record "$two_files; rm -r checked; ln -s outside checked" step
run record "$two_files; touch checked/extra.tar" step
run take false step
run take false step
run() {
script=$(realpath bazel/checked.sh)
set -euo pipefail
tar -rf "$entry" new
tar() {
two_files='mkdir bin/out; echo a > bin/out/a; echo b > bin/out/b'
unset -f tar
}
}
}
}
