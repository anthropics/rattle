#!/bin/bash
# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0

# After each edit that adds or changes one item, checks that an incremental build prints what a fresh
# one does, and that their programs exit alike. It runs those programs, so it needs a sandbox.
set -euo pipefail

rattle=$(realpath -s "$RATTLE")
core=$(realpath -s "$(dirname "$0")/../../library/core/core")
mkdir -p "$1"
cd "$1"

build() {
    "$rattle" build --unproved --crate-name app "$@" \
        "core=$core.rti" low=low.rt,core mid=mid.rt,core,low app=app.rt,core,mid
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

cat > low.rt <<'END'
#[derive(Clone, Copy)]
pub struct Cell { pub value: u8 }
#[macro_export]
macro_rules! step { () => { 1u8 }; }
pub const fn twice(n: u8) -> u8 { n + n }
pub fn none() -> u8 { 0 }
#[derive(Clone, Copy)]
pub enum Side { Left, Right }
END
cat > mid.rt <<'END'
pub use low::Cell;
use low::Side::Left;
use low::none;
pub fn left() -> u8 { Left as u8 + none() }
