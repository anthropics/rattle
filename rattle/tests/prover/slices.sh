#!/bin/bash
# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0

# A verdict takes only what its program reaches of a sliced crate, and still checks all of that.
source "$(dirname "$0")/steps.sh"
library=lib

proving_step() {
  step "$@" "${logic[@]}" --checked-logic "$work/lib.logic" --untracked
}

# Takes the number that `status` promises and returns.
write_library() {
  cat > "$work/lib.rt" << END
#[lang = "prelude"] pub mod prelude {}
pub trait Give { fn give(self) -> u8; }
struct Nine;
impl Give for Nine { fn give(self) -> u8 { let Nine = self; nine() } }
fn nine() -> u8 { 9 }
pub fn giver() -> impl Give { Nine }
pub fn status() -> u8 ensures { result ≡ $1 } { $1 }
static MARK: u64 = 0x7a7a7a7a7a7a7a7a;
pub fn mark() -> &'static u64 { &MARK }
pub fn through<T: Give>(it: T) -> u8 { it.give() }
pub trait Step { const BY: isize; }
impl Step for u8 { const BY: isize = -1; }
pub fn step<T: Step>() -> isize { T::BY }
pub mod raw {
    pub fn eight() -> u8 { 8 }
    pub struct Eight;
    impl crate::Give for Eight { fn give(self) -> u8 { let Eight = self; 8 } }
}
END
}

cat > "$work/Lib.antt" << 'END'
pub from native.List use lengths as default_tactic
END
proofs=(--antt "Lib.antt=$work/Lib.antt")

prove_library() {
  proving_step theorem lib --sliced --unproved-module raw --contracts "$work/lib.contracts" "${proofs[@]}" "$work/lib.rt"
}

# Takes the body of a `main` that claims to return 7.
verdict() {
  local source=(--interface "$work/lib.interface" --codegen-interface "$work/lib.codegen-interface" "$work/app.rt")
  echo "fn main() -> u8 ensures { result ≡ 7 } { $1 }" > "$work/app.rt"

  proving_step theorem app --contracts "$work/lib.contracts" "${proofs[@]}" "${source[@]}" &&
    proving_step verdict app "$work"/{lib,app}.theorem
}

fail() {
  echo "$1"
  exit 1
}

write_library 7
step logic lib "${logic[@]}"
step interface lib "$work/lib.rt"
step codegen-interface lib "$work/lib.rt"
proving_step contracts lib "$work/lib.rt"
prove_library
proving_step typing lib "$work/lib.theorem"

verdict 'lib::mark(); lib::status()'
grep -aq zzzzzzzz "$work/app.verdict" || fail "a static that main reaches is missing"

verdict 'lib::Give::give(lib::giver()); lib::status()'
! grep -aq zzzzzzzz "$work/app.verdict" || fail "a static that nothing reaches is linked"

proving_step verdict app --mir "$work"/{lib,app}.theorem
[ "$(head -c 4 "$work/app.verdict" | tr -d '\0')" != $'\x7fELF' ] || fail "--mir wrote an executable"
grep -aq lib::nine "$work/app.verdict" || fail "the MIR lacks a function that main reaches"
! grep -aq lib::MARK "$work/app.verdict" || fail "the MIR has a static that nothing reaches"

verdict 7

# A negative word's static needs wide pointers, though no function here does.
verdict 'lib::step::<u8>(); 7'

# Nothing in an unproved module may be reached, whether directly or through a bound.
for call in 'lib::raw::eight()' 'lib::through(lib::raw::Eight)'; do
  if ! fails verdict "$call; 7" || ! grep -q "lib::raw::.*theorem leaves out" "$work/errors"; then
    cat "$work/errors"
    fail "expected a refusal of $call"
  fi
done

# The library's theorem is now of another contract than the one that `main` relies on.
verdict 'lib::status()'
write_library 8
proving_step contracts lib "$work/lib.rt"
prove_library
if ! fails proving_step verdict app "$work"/{lib,app}.theorem || ! grep -q "one build" "$work/errors"; then
  cat "$work/errors"
  fail "expected a refusal of the changed contract"
fi


# A function that nothing reaches may use what has no theorem, if its crate is sliced.
echo '#[lang = "prelude"] pub mod prelude {}
#[lang = "drop"] pub trait Drop { fn drop(&mut self); }
