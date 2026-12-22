







































      --codegen-interface "$1/low.rtc" --interface "$work/std.rti" --codegen-interface "$work/std.rtc" "$2"
      --interface "$work/core.rti" --codegen-interface "$work/core.rtc" --interface "$1/low.rti" \
      echo 'pub fn pick<T: Copy>(_: T) -> u8 { 2 }' > "$work/c.rt"
      fails '`app` was compiled against another version of `c`' link_specialized
      link_specialized
      sed -i 's/2/1/' "$work/c.rt"
      specialize app "$work/app.rt" "$above" $kind core c
      specialize c "$work/c.rt" "$below" $kind core
      specialize c "$work/c.rt" "$below" $kind core
    "$RATTLE" build --unproved $level --crate-name app --output "$work/app" core="$work/core.rti" \
    --interface "$work/other/core.rti" --codegen-interface "$work/other/core.rtc" \
    --interface "$work/std.rti" --codegen-interface "$work/std.rtc" "$work/empty.rt"
    --output "$work/c.rti" --codegen-output "$work/c.rtc" "$work/c.rt"
    below+=("$work/$dependency.$4")
    below+=("$work/$dependency.rtg")
    build_over $level
    c="$work/c.rti,core" d="$work/d.rti,core,c" app="$work/app.rt,core,d"
    cat "$work/errors"
    core="$work/core.rti" c="$work/c.rti,core" app="$work/app.rt,core,c" < /dev/null
    done
    echo "$1" > "$work/c.rt"
    echo "$3" > "$work/c.rt"
    echo "expected an error with: $1"
    echo "fn main() -> u8 { $2 }" > "$work/app.rt"
    echo "fn main() -> u8 { $4 }" > "$work/app.rt"
    exit 1
    fails "$3" "$RATTLE" $step --crate-name app --output "$work/out" \
    fails 'another version of `c`' build_over $level
    for kind in rtb rtg; do
    low="$1/low.rti,core" std="$work/std.rti,core,low" app="$2,core,low,std"
    options+=(--interface "$work/$dependency.rti" --codegen-interface "$work/$dependency.rtc")
    options+=(--interface "$work/$dependency.rti" --codegen-interface "$work/$dependency.rtl")
    options+=(--interface "$work/$dependency.rti" --codegen-interface "$work/$dependency.rtl")
    publish
    publish
    specialize c "$work/c.rt" '' rtg core
  "$RATTLE" bodies "${options[@]}" --output "$2/$1.rtb" "$2/$1.rt"
  "$RATTLE" bodies "${options[@]}" --output "$work/$1.rtb" "$2"
  "$RATTLE" build --unproved "$@" --crate-name app --output "$work/app" \
  "$RATTLE" codegen-interface "${options[@]}" --output "$work/$1.rtl" "$2"
  "$RATTLE" export --crate-name "$1" --output "$2/$1.rtg" "$2/$1.rtb"
  "$RATTLE" export --crate-name "$1" --output "$work/$1.rtg" "$work/$1.rtb"
  "$RATTLE" interface "${options[@]}" --output "$2/$1.rti" --codegen-output "$2/$1.rtc" "$2/$1.rt"
  "$RATTLE" interface "${options[@]}" --output "$work/$1.rti" "$2"
  "$RATTLE" interface --crate-name c --interface "$work/core.rti" --codegen-interface "$work/core.rtl" \
  "$RATTLE" link --unproved --crate-name app --output "$work/app" "$work"/{core,a,a,b,app}.rto
  "$RATTLE" link --unproved --crate-name app --output "$work/app" "$work"/{core,a,b,app}.rto
  "$RATTLE" link --unproved --crate-name app --output "$work/app" "$work"/{core,b,app}.rto
  "$RATTLE" link --unproved --crate-name app --output "$work/app" "$work"/{core,c,app}.rts
  "$RATTLE" link --unproved --crate-name app --output "$work/app" "$work/core.rti"
  "$RATTLE" object --baseline "${options[@]}" --output "$work/$1.rto" "$2"
  "$RATTLE" object --crate-name "$1" $3 --output "$work/$1.rts" "$work/$1.rtb" "${below[@]}"
  "$RATTLE" object --crate-name "$1" --output "$2/$1.rts" "$2/$1.rtb" "${below[@]}"
  "${point/'pub x: u8, pub y: u8'/'pub y: u8, pub x: u8'}" 'c::Point::new().x'
  'fn first(&self) -> u8; fn second(&self) -> u8;' 'fn second(&self) -> u8; fn first(&self) -> u8;'
  'match b::it::left() { b::it::Side::Left => 1, b::it::Side::Right => 2 }' 'Left, Right' 'Right, Left'
  'pub fn get(it: &u8) -> u8 { *it }' 'c::get(&1)'
  'pub struct It; impl It { pub fn get(it: u8) -> u8 { it } }' 'c::It::get(1)'
  'use b::it::Pair; fn first(it: &dyn Pair) -> u8 { it.first() } b::it::with(first)' \
  'use b::it::Pick; b::it::It.pick()' 'pub struct It;' 'pub struct It; impl It { pub fn pick(&self) -> u8 { 2 } }'
  --codegen-output "$work/other/core.rtc" "$work/other/src/lib.rt"
  build "$1" "$2" "${@:5}"
  build a "$work/a.rt" core
  build app "$work/app.rt" core b
  build b "$work/b.rt" core a
  build_libraries "$1"
  build_libraries "${1/"$3"/"$4"}"
  build_program
  build_program
  build_program
  cmp "$work/app.rto" "$work/before.rto"
  core="$work/core.rti" std="$work/std.rti,core" app="$work/empty.rt,core,std"
  core="$work/other/core.rti" std="$work/std.rti,core" app="$work/empty.rt,core,std"
  cp "$work"/c.{rtl,rtc}
  cp "$work"/d.{rtl,rtc}
  cp "$work/app.rto" "$work/before.rto"
  done
  done
  done
  done
  done
  done
  echo "$1" > "$work/a.rt"
  echo "fn main() -> u8 { $2 }" > "$work/app.rt"
  echo 'pub fn get(it: &u8) -> u8 { *it }' > "$work/c.rt"
  echo 'pub use a as it;' > "$work/b.rt"
  edit "$@"
  edit "$@"
  fails "$3" "$RATTLE" build --unproved --crate-name app --output "$work/out" core="$work/core.rti" \
  fails '`app` was compiled against another version of `b`' link
  fails '`d` was compiled against another version of `c`' \
  fails 'built against a `core`' "$RATTLE" $step --crate-name app --output "$work/out" \
  fi
  for above in '' -O3; do
  for dependency in "${@:3}"; do
  for dependency in "${@:3}"; do
  for dependency in "${@:5}"; do
  for level in '' --baseline -O3 --incremental '--incremental --baseline'; do
  for step in interface bodies; do
  if "${@:2}" 2> "$work/errors" || ! grep -qF "$1" "$work/errors"; then
  link
  link
  link
  local options=(--crate-name "$1" --library-crates core)
  local options=(--crate-name "$1" --library-crates core) below=()
  local options=(--crate-name "$1" --library-crates core,low,std) below=()
  low="$work/low.rti,core" std="$work/std.rti,core,low" app="$work/colliding.rt,core,low,std"
  low="$work/low.rti,core" std="$work/std.rti,core,low" app="$work/empty.rt,core,low,std"
  sed -i 's/&u8/\&u64/; s/*it/*it as u8/' "$work/c.rt"
  specialize c "$work/c.rt" '' rtg core
  specialize c "$work/c.rt" '' rtg core
  specialize d "$work/d.rt" '' rtg core c
"$RATTLE" bodies "${below[@]}" --output "$work/std.rtb" "$work/std.rt"
"$RATTLE" build --unproved --crate-name app --output "$work/out" \
"$RATTLE" build --unproved --crate-name app --output "$work/out" core="$work/core.rti" \
"$RATTLE" export --crate-name std --output "$work/std.rtg" "$work/std.rtb"
"$RATTLE" interface "${below[@]}" --output "$work/std.rti" --codegen-output "$work/std.rtc" "$work/std.rt"
"$RATTLE" interface --crate-name core --library-crates core --output "$work/other/core.rti" \
"$RATTLE" object --crate-name std --output "$work/std.rts" "$work/std.rtb" "$work/core.rtg"
# A build refuses a built crate whose interfaces are newer than its code.
# A computed value leaves no trace of the type in MIR.
# A file's second word names its compiler.
# A specialized object has copies of its dependencies' bodies. Takes a crate's name, its root, its options, the
# An earlier verdict's list of axioms doesn't stay beside another executable.
# An object doesn't grow with its dependencies.
# Copyright 2026 Anthropic PBC
# Each step and a build refuse a `std` over another `core`.
# Edits a library without rebuilding all of its files or the program, and checks that this is refused.
# Either level links over either, from all bodies or from the exported ones.
# kind of bodies that it reads and then its dependencies.
# MIR has one type for all references.
# Or over another version of a crate that it is made from, whose private names still count.
# Or whose code is older than a signature below it.
# SPDX-License-Identifier: Apache-2.0
# Takes a part of the error, and then a command.
# Takes the crate's name, its root, and then its dependencies.
# Takes the folder of `low`, the program and the error.
# Takes the library and the body of `main`, and then both after the edit.
# Takes the library, the body of `main`, and an edit of the library as two strings.
# The program sees `a` only through `b`, which is always rebuilt.
#!/bin/bash
#[derive(Clone, Copy)] struct Both;
(($(wc -c < "$work/b.rto") < 1024))
[[ ! -e $work/app.axioms ]]
below=(--crate-name std --library-crates core,std --interface "$work/core.rti" --codegen-interface "$work/core.rtc")
build core "$(dirname "$0")/../../library/core/src/lib.rt"
build() {
build_libraries() {
build_over() {
build_program() {
cp "$work"/core.{rtl,rtc}
cp "$work"/core.{rts,rtg} "$work/other"
cp -rL "$(dirname "$0")/../../library/core/src" "$work/other"
done
done
done
echo 'fn main() -> u8 { b::it::Point::new().x }' > "$work/app.rt"
echo 'fn main() -> u8 { c::pick(0u8) }' > "$work/app.rt"
echo 'fn main() -> u8 { d::get() }' > "$work/app.rt"
echo 'fn main() {}' > "$work/empty.rt"
echo 'pub fn added() {}' >> "$work/other/src/lib.rt"
echo 'pub fn get() -> u8 { c::get(&1) }' > "$work/d.rt"
echo 'pub fn Thing() -> u8 { 2 } fn main() -> u8 { Thing() + std::f(&0u8) }' > "$work/colliding.rt"
echo 'pub struct It(pub u8); fn xgjefdabIwNQVNO() -> u8 { 1 } pub fn f<T>(_: &T) -> u8 { xgjefdabIwNQVNO() }' > "$work/low.rt"
echo 'pub use core::option::Option;' > "$work/std.rt"
echo 'pub use low::{It, f};' > "$work/std.rt"
edit "$source" "$item" 'impl Source for Bytes { type Item = u8; }' ''
edit() {
fails '`b` depends on `a`, whose object is missing' \
fails 'another version of `b`' link
fails 'b.rti was written by another version of the compiler' build_program
fails 'b.rto was written by another version of the compiler' link
fails 'built against a `core`' "$RATTLE" build --unproved --crate-name app --output "$work/out" \
fails 'core.rti is the wrong kind of file: expected `object`, found `interface`' \
fails 'two crates are named `a`' \
fails 'two items have the id' "$RATTLE" build --unproved --crate-name app --output "$work/out" core="$work/core.rti" \
fails() {
for below in '' -O3; do
for level in '' --baseline -O3 --incremental; do
for step in interface codegen-interface bodies 'object --baseline'; do
impl Pair for Both { fn first(&self) -> u8 { 1 } fn second(&self) -> u8 { 2 } }
impl Point { pub fn new() -> Point { Point { x: 1, y: 2 } } }'
impl Source for Bytes { type Item = u8; }'
item='core::mem::size_of::<<b::it::Bytes as b::it::Source>::Item>() as u8'
link
link() {
link_specialized() {
mkdir -p "$work"
mkdir -p "$work/other"
point='#[derive(Clone, Copy)] pub struct Point { pub x: u8, pub y: u8 }
private='pub struct Private { x: u8 }' size='core::mem::size_of::<b::it::Private>()'
pub fn with(f: fn(&dyn Pair) -> u8) -> u8 { f(&Both) }' \
pub struct Bytes;
publish() {
publish_library low "$work" core
publish_library low "$work/other" core
publish_library std "$work" core low
publish_library() {
refused "$point" 'b::it::Point::new().x' 'impl Point {' 'pub fn added() {} impl Point {'
refused "$point" 'b::it::Point::new().x' 'pub x: u8, pub y: u8' 'pub y: u8, pub x: u8'
refused "$private" "let it = [0u8; $size]; it.len() as u8" 'x: u8' 'x: u64'
refused "$private" "static IT: usize = $size; IT as u8" 'x: u8' 'x: u64'
refused "$source" "$item" '= u8' '= u16'
refused '#[derive(Clone, Copy)] pub enum Side { Left, Right } pub fn left() -> Side { Side::Left }' \
refused '#[macro_export] macro_rules! limit { () => { 2 } }' 'b::it::limit!()' '{ 2 }' '{ 1 }'
refused 'pub const fn limit() -> u8 { 2 }' 'const IT: u8 = b::it::limit(); IT' '{ 2 }' '{ 1 }'
refused 'pub const LIMIT: u8 = 2;' 'b::it::LIMIT' '= 2' '= 1'
refused 'pub fn is_zero(it: &u8) -> bool { *it == 0 }' 'b::it::is_zero(&0) as u8' '&u8' '&u64'
refused 'pub trait Pair { fn first(&self) -> u8; fn second(&self) -> u8; }
refused 'pub trait Pick { fn pick(&self) -> u8; } pub struct It; impl Pick for It { fn pick(&self) -> u8 { 1 } }' \
refused() {
refused_by_build "$point" 'c::Point::new().x' \
refused_by_build 'pub fn get(it: &u64) -> u8 { *it as u8 }' 'c::get(&1)' \
refused_by_build 'pub fn get(it: &u8) -> u8 { *it }' 'c::get(&1)' 'pub fn get(it: u8) -> u8 { it }' 'c::get(1)'
refused_by_build 'pub struct It; impl It { pub fn get(it: &u8) -> u8 { *it } }' 'c::It::get(&1)' \
refused_by_build 'pub unsafe fn get() -> u8 { 1 }' 'unsafe { c::get() }' 'pub fn get() -> u8 { 1 }' 'c::get()'
refused_by_build() {
refused_over_part "$work/other" "$work/empty.rt" 'different versions of an item'
refused_over_part() {
sed 's/(pub u8)/(pub u16)/' "$work/low.rt" > "$work/other/low.rt"
sed -i '1s/ / other/' "$work"/b.{rti,rto}
set -euo pipefail
source='pub trait Source { type Item; }
specialize core "$(dirname "$0")/../../library/core/src/lib.rt" '' rtg
specialize() {
touch "$work/app.axioms"
unchanged "$point" 'b::it::Point::new().x' 'impl Point {' 'fn added() {} impl Point {'
unchanged "$point" 'b::it::Point::new().x' 'x: 1' 'x: 3'
unchanged() {
work=$1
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
}
}
}
}
