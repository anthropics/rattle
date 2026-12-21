










      'pub user {𝓁} : user-needs {𝓁}' "user = record { $3 }" > "$work/Lib.antt"
    ! grep -qF -- "$2" "$work/errors"; then
    cat "$work/errors"
    echo "expected an error with: $2"
    exit 1
    printf '%s\n' 'from RattleGenerated.Prelude use ThisTarget' 'mod proofs ⦃this_target : ThisTarget⦄ where' 'from Rattle.app.crate.needs use user-needs' \
    source+=(--antt "Lib.antt=$work/Lib.antt")
  $(find -L "$core/proofs" -path '*/proofs/Impls*.antt' -printf '--antt ../proofs/%P=%p\n')
  echo "$1 $callers" > "$work/app.rt"
  fi
  fi
  if ! fails proving_step theorem app "${source[@]}" --contracts "$work/app.contracts" "${only[@]}" ||
  if (($# > 2)); then
  local source=(--interface "$work/core.interface" --contracts "$work/core.contracts" "$work/app.rt")
  proving_step contracts app "${source[@]}"
  step "$@" "${logic[@]}" --checked-logic "$work/core.logic"
# A closure's clause is checked even if nothing uses or keeps it.
# A function that is passed by name keeps its contract, so a bound is no way around it.
# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0
# Takes a crate's source, words that the errors about its function `user` have, and maybe that one's answers.
#!/bin/bash
#[total] fn any<F: FnOnce(u8) -> u8 + Unconditional>(f: F) -> u8 { f(0) }'
callers='fn apply<F: FnOnce(u8) -> u8 + Drop>(f: F, x: u8) requires { F-FnOnce.pre f x } {}
core=$(dirname "$0")/../../library/core
false_clause='|x: u8| -> u8 ensures { ⊥ } { x }'
library=core
long='fn f(_a: u8, _b: u8, _c: u8, _d: u8, _e: u8, _f: u8, _g: u8, _h: u8, _i: u8, _j: u8, _k: u8, _l: u8, _m: u8, _n: u8, _o: u8, _p: u8, x: u8) -> u8'
only=()
only=(--only user)
positive='fn f(x: u8) -> u8 requires { 0 < x } { x }'
proving_step contracts core "$core/src/lib.rt" $(find -L "$core/specs" -name '*.antt' -printf '--antt %P=%p\n') \
proving_step() {
refused "$long ensures { ⊤ } { x } fn user() { let _p = f; }" 'over 16 parameters'
refused "$long requires { 0 < x } { x } fn user() { let _p = f; }" 'over 16 parameters'
refused "$positive fn user() { any(f); }" 'may have a `requires` as `Unconditional`'
refused "$positive fn user() { apply(f, 0); }" 'goal apply-requires'
refused "$positive fn user() { apply(f, 0); }" 'Lib.antt:5' 'apply-requires = λ _. record { lower = omega }'
refused "$positive fn user() { apply(f, 0); }" 'Lib.antt:5' 'apply-requires = λ _. tt'
refused "const X: fn(u8) -> u8 = $false_clause;" 'X-closure-1'
refused "const X: u8 = { let f = $false_clause; 1 };" 'never called'
refused "static X: fn(u8) -> u8 = $false_clause;" 'X-closure-1'
refused "static X: u8 = { let f = $false_clause; 1 };" 'X-closure-1'
refused '#[never_panics] fn f(x: u8) -> u8 { x } #[total] fn user() { any(f); }' 'goal any-ends'
refused '#[unconfined] fn f(x: u8) -> u8 { x } fn user() { any(f); }' 'may do any IO'
refused 'fn f(x: u8) -> u8 always io { ⊤ } { x } fn user() { any(f); }' 'is about IO or locks'
refused 'fn f(x: u8) -> u8 ghost n: { ℕ } { x } fn user() { any(f); }' 'a function with ghost parameters'
refused 'fn f(x: u8) -> u8 requires* { ftrue } { x } fn user() { any(f); }' 'a function with starred clauses'
refused 'fn f(x: u8) -> u8 { x } #[never_panics] fn user() { any(f); }' 'goal any-allowed'
refused() {
source "$(dirname "$0")/steps.sh"
step interface core "$core/src/lib.rt"
step logic core "${logic[@]}"
}
}
