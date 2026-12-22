



















    ! grep -qF -- "$words" "$work/errors" || unexpected "no error with: $words"
    grep -qF -- "$words" "$work/errors" || unexpected "an error with: $words"
  #[never_panics] fn is_wall(it: Cell) -> bool { it == Cell::Wall }
  #[total] fn are_same(a: Option<Cell>, b: Option<Cell>) -> bool { a == b }'
  #[total] fn f(a: Option<u8>) { some(0); a.unwrap(); }' 'goal g-ends' 'goal some-allowed' 'goal unwrap-allowed' 'answer each goal'
  $(find -L "$core/proofs" -path '*/proofs/Impls*.antt' -printf '--antt ../proofs/%P=%p\n')
  'from Rattle.app.crate.given use f-given' > "$work/Invariants.antt"
  'mark `Cell` `#[total]`, or start the crate with `#![total(derives)]`' 'remove its `#[never_panics]`'
  'remove `#[partial]` from `A`'
  'remove `#[partial]` from `g`' 'mark it `#[partial]`' 'answer each other goal' 'pub f-overflow_add-result'
  cat "$work/errors"
  done
  done
  echo "$1" > "$work/app.rt"
  echo "expected $1"
  exit 1
  fails proved "$1" || unexpected "a refusal of: $1"
  for words in "${@:2}"; do
  for words; do
  proving_step theorem app --interface "$work/core.interface" --contracts "$work/core.contracts" "${proofs[@]}" "$work/app.rt"
  step "$@" "${logic[@]}" --checked-logic "$work/core.logic"
# ---- A goal that needs a mark
# ---- A recursion's size can be pasted
# ---- A refused function's goals aren't also reported as missing
# ---- The default tactic
# A clause of the caller's or the callee's may make the goal true.
# A derived drop needs no mark of its own.
# Checks that an error advises only what applies, and that following its advice works.
# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0
# Takes a crate's source, and then words that its errors have.
# Takes a crate's source.
#!/bin/bash
but_not 'answer each'
but_not 'default_tactic'
but_not 'lets it' 'to let'
but_not 'mark `B`'
but_not 'to let `eq`'
but_not() {
cell='#[derive(Clone, Copy, PartialEq)] enum Cell { Wall, Open }
core=$(dirname "$0")/../../library/core
down='#[total] fn f<level m, T>(it: &T, n: u8) { if n > 0 { f(it, n - 1) } }'
halve='fn f(a: u8) -> u8 { a / 2 + 1 }'
library=core
printf '%s\n' 'from RattleGenerated.Prelude use ThisTarget' 'mod invariants ⦃this_target : ThisTarget⦄ where' \
proofs+=(--antt "Invariants.antt=$work/Invariants.antt")
proofs=()
proofs=(--antt "Invariants.antt=$work/Invariants.antt")
proofs=(--antt "Lib.antt=$work/Lib.antt")
proofs=(--antt "Lib.antt=$work/Lib.antt")
proved "#![total(derives)] $cell"
proved "#[total] $cell"
proved "$down"
proved "$halve"
proved '#![total] #[partial] fn g() {} #[partial] fn f() { g() }'
proved() {
proving_step contracts core "$core/src/lib.rt" $(find -L "$core/specs" -name '*.antt' -printf '--antt %P=%p\n') \
proving_step() {
sed -n '/define it in.*like this:/,/ = /s/^      //p' "$work/errors" | sed 's/= \.\./= n/' > "$work/Invariants.antt"
sed -n 's/^ *\(.* as default_tactic\)$/\1/p' "$work/errors" > "$work/Lib.antt"
source "$(dirname "$0")/steps.sh"
step interface core "$core/src/lib.rt"
step logic core "${logic[@]}"
told "$cell" 'the derived `Cell::eq` lets it panic' 'goal eq-allowed is false' "only what its bounds' methods do" \
told "$down" 'needs a size'
told "$halve" 'to have the default tactic try every goal' 'or answer each goal'
told '#![total] #[derive(Clone, Copy, PartialEq)] #[partial] struct A(u8); #[derive(Clone, Copy, PartialEq)] struct B(A);' \
told '#![total] #[partial] fn g() {} fn f(a: u8) -> u8 { g(); a + 1 }' 'lets it run forever or panic' \
told '#[unconfined] fn io() {} fn f() { io() }' 'mark the function `#[unconfined]`' 'found 1 error'
told '#[unconfined] fn io() {} fn g() { io() }' 'mark the function `#[unconfined]`' 'has no `f-given`'
told 'fn f(a: u8) -> u8 { a + 1 } #[total] fn g(a: &u8) { while *a > 9 {} }' "its tactic doesn't prove" "proofs/ doesn't answer"
told 'fn g() {} fn some(a: u8) total_if { a ≡ 0 } panics_only_if { a ≡ 1 } { if a == 1 { g() } }
told 'struct A; impl Drop for A { fn drop(&mut self) {} } #[derive(Drop)] struct B(A); #[total] fn f(it: B) {}' 'the derived `B::drop`'
told() {
unexpected() {
}
}
}
}
}
