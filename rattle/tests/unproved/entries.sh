#!/bin/bash
# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0

# After each edit to a `main` or to what defines another crate's function, checks that an incremental
# build prints what a fresh one does. It runs the programs, so it needs a sandbox. Its last argument
# may be `--baseline`.
set -euo pipefail

rattle=$(realpath -s "$RATTLE")
core=$(realpath -s "$(dirname "$0")/../../library/core/core")
level=
[[ ${!#} != --baseline ]] || level=--baseline
mkdir -p "$1"
cd "$1"

build() {
    "$rattle" build --unproved $level --crate-name app --library-crates core,alloc "$@" \
        "core=$core.rti" alloc=alloc.rt,core low=low.rs,core,alloc app=app.rt,core,alloc,low
}

status() {
    [[ -e $1 ]] || { echo none; return; }
    "./$1" && echo 0 || echo $?
}

# Takes the program's status, or `none` if the build should fail.
expect() {
    read -r answer <&"${COPROC[0]}"
    build --output fresh 2> fresh.errors && fresh=ok || fresh=failed
    diff fresh.errors errors
    found="$answer $(status app) $(status fresh)"
    [[ $found == "$fresh $1 $1" ]] || { echo "expected $fresh $1 $1, and found $found"; cat errors; exit 1; }
    : > errors
}

# edit FILE OLD NEW STATUS
edit() {
    text=$(< "$1")
    echo "${text/"$2"/"$3"}" > "$1"
    echo >&"${COPROC[1]}"
    expect "$4"
}

# What a `main` brings stands for the default allocator.
cat > alloc.rt <<'END'
