#!/bin/bash
# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0

# Each odd name here is chosen so that two paths have the same hash. The program is then refused for that,
# or is proved as under any other name.
source "$(dirname "$0")/steps.sh"
library=core

proving_step() {
  step "$@" "${logic[@]}" --checked-logic "$work/core.logic"
}

# prove CRATE SOURCE DEPENDENCY...
prove() {
  local interfaces=() contracts=() name
  for name in "${@:3}"; do
    interfaces+=(--interface "$work/$name.interface")
    contracts+=(--contracts "$work/$name.contracts")
  done

  echo "$2" > "$work/$1.rt"
  local source=("${interfaces[@]}" "$work/$1.rt")
  step interface "$1" "${source[@]}" &&
    proving_step contracts "$1" "${source[@]}" "${contracts[@]}" &&
    proving_step theorem "$1" "${source[@]}" "${contracts[@]}" --contracts "$work/$1.contracts" ${only:-}
}

# verdict DEPENDENCY...
verdict() {
  proving_step verdict app --fuel 0 --no-fallback $(printf "$work/%s.theorem " "$@" app)
}

refused() {
  if ! fails "$@" || ! grep -q "${words:-have the same hash}" "$work/errors"; then
    echo "expected a collision in: $*"
    cat "$work/errors"
    exit 1
  fi
}

step logic core "${logic[@]}"

# Takes a name, and prints a struct whose fields its contracts hide.
hidden() {
  echo "pub struct $1 { count: u8 } impl core::Model for $1 { ghost Value = { ℕ }; ghost $1 = { λ count. count }; }"
}

prove core '#[lang = "prelude"] pub mod prelude {} #[lang = "model"] pub trait Model {}'

# It has the id of app::seven, which would count as having no statement and go unproved.
prove lib "mod m { $(hidden z9o0aqstyhiW3B) }" core
refused prove app 'pub fn seven() -> u8 ensures { result ≡ 7 } { 8 }' core lib

# It has the id of lib::f, whose summary it would replace.
prove lib 'pub fn f() {}'
prove other 'trait ze9ihx0mt83xv {}'
refused prove app 'fn g() { lib::f() }' lib other

# These have the id of app::main. Only the verdict sees the second.
main='fn main() -> u8 { 7 }'
prove lib 'struct za7oL9xkKJhlU(u8);'
refused prove app "$main" lib

only='--only f' prove lib 'pub fn f() {} mod m { fn zkr2x_2sk25R15() {} }'
prove app "$main" lib
refused verdict lib

