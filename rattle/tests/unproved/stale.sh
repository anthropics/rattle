#!/bin/bash
# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0

# Edits a library without rebuilding all of its files or the program, and checks that this is refused.
set -euo pipefail

work=$1
mkdir -p "$work"

# Takes the crate's name, its root, and then its dependencies.
build() {
  local options=(--crate-name "$1" --library-crates core)
  for dependency in "${@:3}"; do
    options+=(--interface "$work/$dependency.rti" --codegen-interface "$work/$dependency.rtl")
  done
  "$RATTLE" interface "${options[@]}" --output "$work/$1.rti" "$2"
  "$RATTLE" codegen-interface "${options[@]}" --output "$work/$1.rtl" "$2"
  "$RATTLE" object --baseline "${options[@]}" --output "$work/$1.rto" "$2"
}

# The program sees `a` only through `b`, which is always rebuilt.
build_libraries() {
  echo "$1" > "$work/a.rt"
  build a "$work/a.rt" core
  echo 'pub use a as it;' > "$work/b.rt"
  build b "$work/b.rt" core a
}

build_program() {
  build app "$work/app.rt" core b
}

link() {
  "$RATTLE" link --unproved --crate-name app --output "$work/app" "$work"/{core,a,b,app}.rto
}

# Takes the library, the body of `main`, and an edit of the library as two strings.
edit() {
  build_libraries "$1"
  echo "fn main() -> u8 { $2 }" > "$work/app.rt"
  build_program
  link
  build_libraries "${1/"$3"/"$4"}"
}

# Takes a part of the error, and then a command.
fails() {
  if "${@:2}" 2> "$work/errors" || ! grep -qF "$1" "$work/errors"; then
    echo "expected an error with: $1"
    cat "$work/errors"
    exit 1
  fi
}

refused() {
  edit "$@"
  fails '`app` was compiled against another version of `b`' link
  build_program
  link
}

unchanged() {
  edit "$@"
  link
  cp "$work/app.rto" "$work/before.rto"
  build_program
  cmp "$work/app.rto" "$work/before.rto"
}

build core "$(dirname "$0")/../../library/core/src/lib.rt"

refused '#[derive(Clone, Copy)] pub enum Side { Left, Right } pub fn left() -> Side { Side::Left }' \
  'match b::it::left() { b::it::Side::Left => 1, b::it::Side::Right => 2 }' 'Left, Right' 'Right, Left'

point='#[derive(Clone, Copy)] pub struct Point { pub x: u8, pub y: u8 }
impl Point { pub fn new() -> Point { Point { x: 1, y: 2 } } }'
refused "$point" 'b::it::Point::new().x' 'pub x: u8, pub y: u8' 'pub y: u8, pub x: u8'

refused 'pub trait Pair { fn first(&self) -> u8; fn second(&self) -> u8; }
#[derive(Clone, Copy)] struct Both;
impl Pair for Both { fn first(&self) -> u8 { 1 } fn second(&self) -> u8 { 2 } }
pub fn with(f: fn(&dyn Pair) -> u8) -> u8 { f(&Both) }' \
  'use b::it::Pair; fn first(it: &dyn Pair) -> u8 { it.first() } b::it::with(first)' \
  'fn first(&self) -> u8; fn second(&self) -> u8;' 'fn second(&self) -> u8; fn first(&self) -> u8;'

refused 'pub const LIMIT: u8 = 2;' 'b::it::LIMIT' '= 2' '= 1'
refused 'pub const fn limit() -> u8 { 2 }' 'const IT: u8 = b::it::limit(); IT' '{ 2 }' '{ 1 }'
refused '#[macro_export] macro_rules! limit { () => { 2 } }' 'b::it::limit!()' '{ 2 }' '{ 1 }'

# A computed value leaves no trace of the type in MIR.
private='pub struct Private { x: u8 }' size='core::mem::size_of::<b::it::Private>()'
refused "$private" "let it = [0u8; $size]; it.len() as u8" 'x: u8' 'x: u64'
refused "$private" "static IT: usize = $size; IT as u8" 'x: u8' 'x: u64'

source='pub trait Source { type Item; }
pub struct Bytes;
impl Source for Bytes { type Item = u8; }'
item='core::mem::size_of::<<b::it::Bytes as b::it::Source>::Item>() as u8'
refused "$source" "$item" '= u8' '= u16'

edit "$source" "$item" 'impl Source for Bytes { type Item = u8; }' ''
fails 'another version of `b`' link

# MIR has one type for all references.
refused 'pub fn is_zero(it: &u8) -> bool { *it == 0 }' 'b::it::is_zero(&0) as u8' '&u8' '&u64'
refused 'pub trait Pick { fn pick(&self) -> u8; } pub struct It; impl Pick for It { fn pick(&self) -> u8 { 1 } }' \
  'use b::it::Pick; b::it::It.pick()' 'pub struct It;' 'pub struct It; impl It { pub fn pick(&self) -> u8 { 2 } }'
refused "$point" 'b::it::Point::new().x' 'impl Point {' 'pub fn added() {} impl Point {'

unchanged "$point" 'b::it::Point::new().x' 'x: 1' 'x: 3'
unchanged "$point" 'b::it::Point::new().x' 'impl Point {' 'fn added() {} impl Point {'

fails '`b` depends on `a`, whose object is missing' \
  "$RATTLE" link --unproved --crate-name app --output "$work/app" "$work"/{core,b,app}.rto

fails 'two crates are named `a`' \
  "$RATTLE" link --unproved --crate-name app --output "$work/app" "$work"/{core,a,a,b,app}.rto

# An earlier verdict's list of axioms doesn't stay beside another executable.
touch "$work/app.axioms"
link
[[ ! -e $work/app.axioms ]]

# A specialized object has copies of its dependencies' bodies. Takes a crate's name, its root, its options, the
# kind of bodies that it reads and then its dependencies.
specialize() {
  local options=(--crate-name "$1" --library-crates core) below=()
  for dependency in "${@:5}"; do
    options+=(--interface "$work/$dependency.rti" --codegen-interface "$work/$dependency.rtl")
    below+=("$work/$dependency.$4")
  done
  build "$1" "$2" "${@:5}"
  "$RATTLE" bodies "${options[@]}" --output "$work/$1.rtb" "$2"
  "$RATTLE" export --crate-name "$1" --output "$work/$1.rtg" "$work/$1.rtb"
  "$RATTLE" object --crate-name "$1" $3 --output "$work/$1.rts" "$work/$1.rtb" "${below[@]}"
}

link_specialized() {
  "$RATTLE" link --unproved --crate-name app --output "$work/app" "$work"/{core,c,app}.rts
}

# Either level links over either, from all bodies or from the exported ones.
