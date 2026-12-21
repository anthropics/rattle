









    "core=$core.rti" low=low.rt,core app=app.rt,core,low 2> errors
    "core=$core.rti" low=low.rt,core app=app.rt,core,low 2> errors
    [[ $answer != ok ]] || { ./app && found=0 || found=$?; }
    [[ $found == "$1" ]] || { echo "expected $1, and found $found"; cat errors; exit 1; }
    echo "$2" > "$1"
    echo "$2" > new
    echo >&"${COPROC[1]}"
    expect "$3"
    found=none
    mv new "$1"
    read -r answer <&"${COPROC[0]}"
! read -r -t 2 answer <&"${COPROC[0]}" || { echo "it built again with no edit"; exit 1; }
! read -r -t 2 answer <&"${COPROC[0]}" || { echo "it built again with no edit"; exit 1; }
! read -r -t 2 answer <&"${COPROC[0]}" || { echo "it built again with no edit"; exit 1; }
! read -r -t 2 answer <&"${COPROC[0]}" || { echo "it built again with no edit"; exit 1; }
# Checks that an incremental build sees an edit to a module that a macro declares. It runs the programs,
# Copyright 2026 Anthropic PBC
# In one step, so that no look finds the file empty.
# save FILE TEXT STATUS
# so it needs a sandbox.
# SPDX-License-Identifier: Apache-2.0
# Takes the program's status, or `none` if the build should fail.
# The call names the file by an argument, or by a `#[path]`.
# With --watch, a file that a macro's text names and that isn't there causes no build until it comes.
#!/bin/bash
cd "$1"
coproc "$rattle" build --unproved --incremental --crate-name app --output app \
coproc "$rattle" build --unproved --watch --crate-name app --output app \
core=$(realpath -s "$(dirname "$0")/../../library/core/core")
echo '#[macro_export] macro_rules! first { ({ $($kept:item)* } $($rest:tt)*) => { $($kept)* }; }' > low.rt
echo 'low::first!({ mod a; } mod b;); pub fn get() -> u8 { a::get() }' > top.rs
echo 'low::first!({ mod a; }); macro_rules! unused { () => { mod b; }; } pub fn get() -> u8 { a::get() }' > top.rs
echo 'mod top; fn main() -> u8 { top::get() }' > app.rt
echo 'pub fn get() -> u8 { 5 }' > top/a.rs
exec {input}>&-
expect 5
expect 6
expect 7
expect 8
expect none
expect none
expect none
expect() {
input=${COPROC[1]} builder=$COPROC_PID
mkdir -p "$1"
mkdir top
rattle=$(realpath -s "$RATTLE")
replace top.rs 'low::first!(d); pub fn get() -> u8 { d::get() }'
replace top/a.rs 'pub fn get() -> u8 { 6 }'
replace top/a.rs 'pub fn get() -> u8 { 7 }'
replace top/d.rs 'pub fn get() -> u8 { 8 }'
replace() {
rm top/a.rs
rm top/b.rs
save low.rt '#[macro_export] macro_rules! first { ($name:ident) => { mod $name; }; ({ $($kept:item)* }) => { $($kept)* }; }' none
save low.rt '#[macro_export] macro_rules! first { ({ $($kept:item)* } $($rest:tt)*) => { $($kept)* $($rest)* }; }' none
save top.rs 'low::first!(c); pub fn get() -> u8 { c::get() }' none
save top.rs 'low::first!({ #[path = "top/a.rs"] mod c; }); pub fn get() -> u8 { c::get() }' 5
save top.rs 'low::first!({ #[path = concat!("top/", "a.rs")] mod c; }); pub fn get() -> u8 { c::get() }' none
save top.rs 'low::first!({ mod a; } mod b;); pub fn get() -> u8 { b::get() }' 3
save top/a.rs 'pub fn get() -> u8 { 1 }' 1
save top/a.rs 'pub fn get() -> u8 { 2 }' 2
save top/a.rs 'pub fn get() -> u8 { 5 }' none
save top/a.rs 'pub fn get() -> u8 { 9 }' 9
save top/b.rs 'fn (' 2
save top/b.rs 'pub fn get() -> u8 { 3 }' 2
save top/b.rs 'pub fn get() -> u8 { 4 }' 4
save top/c.rs 'pub fn get() -> u8 { 7 }' 7
save top/c.rs 'pub fn get() -> u8 { 8 }' 8
save() {
set -euo pipefail
trap "kill $COPROC_PID" EXIT
wait "$builder" || true
}
}
}
