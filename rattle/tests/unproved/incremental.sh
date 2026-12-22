






















        "core=$core.rti" low=low.rti,core lib=lib.rt,core,low app=app.rt,core,lib
    "$rattle" bodies --output low.rtb "${options[@]}"
    "$rattle" build --unproved $level --crate-name app "$@" \
    "$rattle" export --crate-name low --output low.rtg low.rtb
    "$rattle" interface --output low.rti --codegen-output low.rtc "${options[@]}"
    "$rattle" object --baseline --output low.rto "${options[@]}"
    "$rattle" object --crate-name low --output low.rts low.rtb "$core.rtg"
    "./$1" && echo 0 || echo $?
    "core=$core.rti" low=low.rti,core lib=lib.rt,core,low app=app.rt,core,lib 2>> errors
    : > errors
    [[ $found == "$fresh $1 $1" ]] || { echo "expected $fresh $1 $1, and found $found"; cat errors; exit 1; }
    [[ -e $1 ]] || { echo none; return; }
    build --output fresh 2> fresh.errors && fresh=ok || fresh=failed
    diff fresh.errors errors
    echo "${text/"$2"/"$3"}" > "$1"
    echo "pub const LOW: u8 = $1; pub fn low() -> u8 { $1 }" > low.rt
    echo >&"${COPROC[1]}"
    expect "$1"
    fn size() -> u8 { core::mem::size_of::<Self>() as u8 }
    found="$answer $(status app) $(status fresh)"
    impl One for super::Outer {}
    impl One for u8 {}
    impl Two for u8 {}
    local options=(--crate-name low --interface "$core.rti" --codegen-interface "$core.rtc" low.rt)
    pub fn get() -> u8 { 0u8.one() + 0u8.two() }
    pub fn get() -> u8 { super::Outer.get() }
    pub trait One { fn get(&self) -> u8 { 1 } }
    pub trait One { fn one(&self) -> u8 { 1 } }
    pub trait Three {}
    pub trait Two { fn two(&self) -> u8 { 2 } }
    read -r answer <&"${COPROC[0]}"
    rebuild "$4"
    text=$(< "$1")
    use super::traits::*; use super::Sort::Only as One;
    use super::traits::One as _; use super::traits::Two as _;
# A body's `Self` names a generic associated type, whose value changes in the crate below.
# A module's file comes, and is left out for a while.
# A static's pointers lead elsewhere or move, and another's alignment grows.
# After each edit, checks that an incremental build prints what a fresh one does, and that their
# An edit reaches the crates above it.
# An edit to a body patches the same file, even after builds that failed.
# An imported variant hides a glob's trait, and then goes.
# Builds a crate ahead of time, with this number in it.
# Copyright 2026 Anthropic PBC
# edit FILE OLD NEW STATUS
# It also sees a second file for a module.
# It ends with its input.
# programs exit alike. It runs those programs, so it needs a sandbox. Its last argument may be `--baseline`.
# Something else removes, overwrites or links to the executable.
# SPDX-License-Identifier: Apache-2.0
# Takes the program's status, or `none` if the build should fail.
# The link fails.
# Two imports with no name change places, and a third one comes, goes and comes again.
# With --watch, it sees an edit by itself, even one that keeps an old file's size and time.
#!/bin/bash
#[derive(Clone, Copy)]
#[repr(align(16))]
[[ $(status linked) == 45 ]]
[[ ${!#} != --baseline ]] || level=--baseline
build() {
build_low 1
build_low 2
build_low() {
cat > inner.rs <<'END'
cat > inner.rs <<'END'
cat > inner.rs <<'END'
cat > inner.rs <<'END'
cat > lib.rt <<'END'
cd "$1"
cmp app - <&3
coproc "$rattle" build --unproved $level --watch --crate-name app --output app \
coproc build --incremental --output app 2>> errors
core=$(realpath -s "$(dirname "$0")/../../library/core/core")
cp fresh app
cp inner.rs plain
cp inner.rs plain
cp plain inner.rs
cp plain inner.rs
echo "${text/33/34}" 1<> inner.rs
echo '#![cfg(test)] fn left_out() {}' > tests.rs
echo 'fn main() -> u8 { let it = lib::pair(); lib::pick(it.x, it.y) + lib::STEP + 10 }' > app.rt
echo 'pub fn get() -> u8 { 30 }' > inner.rs
echo 'pub trait Rows { type Of<T>; } impl Rows for u8 { type Of<T> = [T; 2]; }' >> lib.rt
edit app.rt '20 }' 'inner::get() } mod inner;' none
edit app.rt 'fn main' 'fn other' none
edit app.rt 'fn other' 'fn main' 43
edit app.rt 10 true none
edit app.rt true 20 26
edit inner.rs ' use super::Sort::Only as One;' '' 14
edit inner.rs ' use super::traits::Three as _;' '' 16
edit inner.rs '#![cfg(test)] ' '' 43
edit inner.rs '&u8 = &BITS[0]' '&u8 = &BITS[1]' 23
edit inner.rs 'align(16)' 'align(4096)' 63
edit inner.rs 'One as _; use super::traits::Two' 'Two as _; use super::traits::One' 16
edit inner.rs 'One as _;' 'One as _; use super::traits::Three as _;' 16
edit inner.rs 'One as _;' 'One as _; use super::traits::Three as _;' 16
edit inner.rs 'Some(&BITS[0]), None, None' 'None, Some(&BITS[1]), Some(&BITS[2])' 63
edit inner.rs 30 31 44
edit inner.rs 31 32 45
edit inner.rs 32 33 46
edit inner.rs pub '#![cfg(test)] pub' none
edit lib.rt '[T; 2]' '[T; 5]' 18
edit lib.rt '[T; 5]; }' '(T, Cell); } pub struct Cell(u8);' 15
edit lib.rt 'Cell(u8)' 'Cell(u8, u8)' 16
edit lib.rt 'fn pick' 'pub fn pick' 33
edit lib.rt 'pub fn pick' 'fn pick' none
edit lib.rt 'pub x: u8, pub y: u8' 'pub y: u8, pub x: u8' 27
edit lib.rt 'STEP: u8 = 4' 'STEP: u8 = 5' 27
edit lib.rt '{ a }' '{ b }' 33
edit() {
END
END
END
END
END
exec 3< app
exec {input}>&-
expect 16
expect 46
expect 47
expect 47
expect none
expect() {
fn at(index: usize) -> u8 { match SOME[index] { Some(it) => *it, None => 0 } }
fn is_off() -> bool { &ALIGNED as *const Aligned as usize % core::mem::align_of::<Aligned>() != 0 }
impl core::ops::Deref for Outer { type Target = Inner; fn deref(&self) -> &Inner { &Inner } }
impl Inner { pub fn get(&self) -> u8 { 2 } }
impl<T> Grid<T, <u8 as lib::Rows>::Of<T>> {
input=${COPROC[1]}
level=
ln app linked
mkdir -p "$1"
mod calls {
mod sum {
mod tests;
mod traits {
mod traits {
pub const STEP: u8 = 4;
pub enum Sort { Only }
pub fn get() -> u8 { *ONE + 8 * (at(0) + at(1) + at(2)) + 100 * is_off() as u8 }
pub fn get() -> u8 { calls::get() }
pub fn get() -> u8 { Grid::<u8, _>::size() }
pub fn get() -> u8 { sum::get() }
pub fn pair() -> Pair { Pair { x: low::low() + low::LOW, y: 8 } }
pub fn pick<T: Copy>(a: T, b: T) -> T { a }
pub struct Inner;
pub struct Outer;
pub struct Pair { pub x: u8, pub y: u8 }
rattle=$(realpath -s "$RATTLE")
rebuild 15
rebuild 15
rebuild 16
rebuild 16
rebuild 22
rebuild 29
rebuild 43
rebuild 46
rebuild 46
rebuild none
rebuild() {
rm app
rm inner.rt
server=$COPROC_PID
set -euo pipefail
sleep 5
static ALIGNED: Aligned = Aligned(0);
static BITS: [u8; 3] = [1, 2, 4];
static ONE: &u8 = &BITS[0];
static SOME: [Option<&u8>; 3] = [Some(&BITS[0]), None, None];
status() {
struct Aligned(u8);
struct Grid<T, R>(R, core::marker::PhantomData<T>);
text=$(< inner.rs)
touch -r inner.rs time
touch -r time inner.rs
touch inner.rt
trap "kill $COPROC_PID" EXIT
wait "$server"
}
}
}
}
}
}
}
}
}
}
}
