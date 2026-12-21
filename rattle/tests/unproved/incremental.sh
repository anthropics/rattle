#!/bin/bash
# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0

# After each edit, checks that an incremental build prints what a fresh one does, and that their
# programs exit alike. It runs those programs, so it needs a sandbox. Its last argument may be `--baseline`.
set -euo pipefail

rattle=$(realpath -s "$RATTLE")
core=$(realpath -s "$(dirname "$0")/../../library/core/core")
level=
[[ ${!#} != --baseline ]] || level=--baseline
mkdir -p "$1"
cd "$1"

# Builds a crate ahead of time, with this number in it.
build_low() {
    echo "pub const LOW: u8 = $1; pub fn low() -> u8 { $1 }" > low.rt
    local options=(--crate-name low --interface "$core.rti" --codegen-interface "$core.rtc" low.rt)
    "$rattle" interface --output low.rti --codegen-output low.rtc "${options[@]}"
    "$rattle" object --baseline --output low.rto "${options[@]}"
    "$rattle" bodies --output low.rtb "${options[@]}"
    "$rattle" export --crate-name low --output low.rtg low.rtb
    "$rattle" object --crate-name low --output low.rts low.rtb "$core.rtg"
}

build() {
    "$rattle" build --unproved $level --crate-name app "$@" \
        "core=$core.rti" low=low.rti,core lib=lib.rt,core,low app=app.rt,core,lib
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

rebuild() {
    echo >&"${COPROC[1]}"
    expect "$1"
}

# edit FILE OLD NEW STATUS
edit() {
    text=$(< "$1")
    echo "${text/"$2"/"$3"}" > "$1"
    rebuild "$4"
}

build_low 1
echo '#![cfg(test)] fn left_out() {}' > tests.rs
cat > lib.rt <<'END'
mod tests;
#[derive(Clone, Copy)]
pub struct Pair { pub x: u8, pub y: u8 }
pub const STEP: u8 = 4;
pub fn pair() -> Pair { Pair { x: low::low() + low::LOW, y: 8 } }
pub fn pick<T: Copy>(a: T, b: T) -> T { a }
END
echo 'fn main() -> u8 { let it = lib::pair(); lib::pick(it.x, it.y) + lib::STEP + 10 }' > app.rt

coproc build --incremental --output app 2>> errors
server=$COPROC_PID
expect 16
rebuild 16

# An edit to a body patches the same file, even after builds that failed.
exec 3< app
edit app.rt 10 true none
rebuild none
edit app.rt true 20 26
cmp app - <&3

# An edit reaches the crates above it.
edit lib.rt 'STEP: u8 = 4' 'STEP: u8 = 5' 27
edit lib.rt 'pub x: u8, pub y: u8' 'pub y: u8, pub x: u8' 27
build_low 2
rebuild 29
edit lib.rt '{ a }' '{ b }' 33
edit lib.rt 'pub fn pick' 'fn pick' none
edit lib.rt 'fn pick' 'pub fn pick' 33

# A module's file comes, and is left out for a while.
edit app.rt '20 }' 'inner::get() } mod inner;' none
echo 'pub fn get() -> u8 { 30 }' > inner.rs
rebuild 43
edit inner.rs pub '#![cfg(test)] pub' none
edit inner.rs '#![cfg(test)] ' '' 43

# The link fails.
edit app.rt 'fn main' 'fn other' none
edit app.rt 'fn other' 'fn main' 43

# Something else removes, overwrites or links to the executable.
rm app
edit inner.rs 30 31 44
cp fresh app
