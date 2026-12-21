#!/bin/bash
# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0

# Checks that an incremental build sees an edit to a module that a macro declares. It runs the programs,
# so it needs a sandbox.
set -euo pipefail

rattle=$(realpath -s "$RATTLE")
core=$(realpath -s "$(dirname "$0")/../../library/core/core")
mkdir -p "$1"
cd "$1"

echo '#[macro_export] macro_rules! first { ({ $($kept:item)* } $($rest:tt)*) => { $($kept)* }; }' > low.rt
echo 'mod top; fn main() -> u8 { top::get() }' > app.rt
echo 'low::first!({ mod a; } mod b;); pub fn get() -> u8 { a::get() }' > top.rs
mkdir top

coproc "$rattle" build --unproved --incremental --crate-name app --output app \
    "core=$core.rti" low=low.rt,core app=app.rt,core,low 2> errors

# Takes the program's status, or `none` if the build should fail.
expect() {
    read -r answer <&"${COPROC[0]}"
    found=none
    [[ $answer != ok ]] || { ./app && found=0 || found=$?; }
    [[ $found == "$1" ]] || { echo "expected $1, and found $found"; cat errors; exit 1; }
}

# save FILE TEXT STATUS
save() {
    echo "$2" > "$1"
    echo >&"${COPROC[1]}"
    expect "$3"
}

# In one step, so that no look finds the file empty.
replace() {
    echo "$2" > new
    mv new "$1"
}

expect none
