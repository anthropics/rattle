












        "core=$core.rti" low=low.rt,core mid=mid.rt,core,low app=app.rt,core,mid
    "$rattle" build --unproved --crate-name app "$@" \
    "./$1" && echo 0 || echo $?
    : > errors
    [[ $found == "$fresh $1 $1" ]] || { echo "expected $fresh $1 $1, and found $found"; cat errors; exit 1; }
    [[ -e $1 ]] || { echo none; return; }
    build --output fresh 2> fresh.errors && fresh=ok || fresh=failed
    diff fresh.errors errors
    echo "${text/"$2"/"$3"}" > "$1"
    echo >&"${COPROC[1]}"
    expect "$4"
    found="$answer $(status app) $(status fresh)"
    read -r answer <&"${COPROC[0]}"
    text=$(< "$1")
# A macro starts to write an item, or to ask where it is.
# A new item changes what an old name means.
# After each edit that adds or changes one item, checks that an incremental build prints what a fresh
# An edit reaches a crate that only sees it through another.
# Copyright 2026 Anthropic PBC
# edit FILE OLD NEW STATUS
# one does, and that their programs exit alike. It runs those programs, so it needs a sandbox.
# SPDX-License-Identifier: Apache-2.0
# Takes the program's status, or `none` if the build should fail.
# What an import leads to goes, or gets another number.
#!/bin/bash
#[derive(Clone, Copy)]
#[derive(Clone, Copy)]
#[derive(Clone, Copy)]
#[macro_export]
// more
// more
build() {
cat > app.rt <<'END'
cat > low.rt <<'END'
cat > mid.rt <<'END'
cd "$1"
coproc build --incremental --output app 2>> errors
core=$(realpath -s "$(dirname "$0")/../../library/core/core")
edit app.rt '// more' 'const BASE: u8 = 50; // more' 81
edit app.rt '// more' 'enum Own {} // more' none
edit app.rt '// more' 'impl Own { fn get(&self) -> u8 { 20 } } // more' 35
edit app.rt '// more' 'struct Cell { value: u8 } // more' none
edit app.rt '// more' 'struct u8; // more' none
edit app.rt '// more' 'trait Other { fn get(&self) -> u8 { 0 } } impl Other for Cell {} // more' none
edit app.rt 'const BASE: u8 = 50;' '' 35
edit app.rt 'enum Own {}' '' 35
edit app.rt 'impl Other for Cell {}' '' 35
edit app.rt 'struct Cell { value: u8 }' '' 35
edit app.rt 'struct u8;' '' 35
edit low.rt '#[macro_export]' '' none
edit low.rt 'Left, Right' 'Right, Left' 36
edit low.rt 'macro_rules! step' '#[macro_export] macro_rules! step' 35
edit low.rt 'n + n' 'n + n + n' 45
edit low.rt 'pub fn none' 'pub fn nothing' none
edit low.rt 'pub fn nothing' 'pub fn none' 35
edit low.rt 'pub value: u8' 'pub value: u8, pub other: u8' none
edit low.rt '{ $crate::twice(3) }' '{ { fn inner() -> u8 { 1 } inner() } }' 28
edit low.rt '{ 1u8 }' '{ $crate::twice(3) }' 40
edit low.rt '{ { fn inner() -> u8 { 1 } inner() } }' '{ line!() as u8 }' 33
edit mid.rt '// more' 'pub struct Own; // more' 35
edit mid.rt 'impl Named for Cell {}' 'impl Named for Cell { fn get(&self) -> u8 { self.other } }' 35
edit mid.rt 'low::step!() }' 'low::step!(), other: 0 }' 45
edit mid.rt 'pub fn cell' $'\npub fn cell' 34
edit() {
END
END
END
exec {input}>&-
expect 25
expect() {
fn main() -> u8 { BASE + read(&cell()) + cell().get() + Own.get() + left() }
fn read(it: &Cell) -> u8 { it.value }
impl Named for Cell {}
impl Named for Own {}
input=${COPROC[1]}
macro_rules! step { () => { 1u8 }; }
mkdir -p "$1"
pub const BASE: u8 = low::twice(2);
pub const fn twice(n: u8) -> u8 { n + n }
pub enum Side { Left, Right }
pub fn cell() -> Cell { Cell { value: low::step!() } }
pub fn left() -> u8 { Left as u8 + none() }
pub fn none() -> u8 { 0 }
pub struct Cell { pub value: u8 }
pub trait Named { fn get(&self) -> u8 { 10 } }
pub use low::Cell;
rattle=$(realpath -s "$RATTLE")
server=$COPROC_PID
set -euo pipefail
status() {
struct Own;
use low::none;
use low::Side::Left;
use mid::*;
wait "$server"
}
}
}
}
