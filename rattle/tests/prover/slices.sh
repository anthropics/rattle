



























      proving_step $it lib "$work/lib.rt"
      proving_step $it mid "${below[@]}" --contracts "$work/lib.contracts" "$work/mid.rt"
      step $it $crate "${below[@]}" "$work/$crate.rt"
    --codegen-interface "$work/mid.codegen-interface" "$work/app.rt"
    [ $crate = lib ] || below=(--interface "$work/lib.interface" --codegen-interface "$work/lib.codegen-interface")
    below=()
    cat "$work/errors"
    cat "$work/errors"
    elif [ $crate = lib ]; then
    else
    fail "expected a refusal of $call"
    fail "expected the refusal: $1"
    fi
    if [ $it != contracts ]; then
    impl crate::Give for Eight { fn give(self) -> u8 { let Eight = self; 8 } }
    proving_step verdict app "$work"/{lib,app}.theorem
    pub fn eight() -> u8 { 8 }
    pub struct Eight;
  cat "$work/errors"
  cat > "$work/lib.rt" << END
  done
  echo "$1"
  echo "fn main() -> u8 ensures { result ≡ 7 } { $1 }" > "$work/app.rt"
  echo "fn main() -> u8 { $1 }" > "$work/app.rt"
  echo "fn pass(it: lib::${it#*:}) { mid::${it%:*}(it) } fn main() -> u8 { 7 }" > "$work/app.rt"
  exit 1
  fail "expected a refusal of the changed contract"
  fi
  fi
  for it in interface codegen-interface contracts; do
  if ! fails verdict "$call; 7" || ! grep -q "lib::raw::.*theorem leaves out" "$work/errors"; then
  if ! fails verdict_over_mid "$2" || ! grep -qF -- "$1" "$work/errors"; then
  local source=(--interface "$work/lib.interface" --codegen-interface "$work/lib.codegen-interface" "$work/app.rt")
  proving_step theorem app "${on_both[@]}" "${proofs[@]}" "$work/app.rt"
  proving_step theorem app "${on_lib[@]}" --interface "$work/mid.interface" \
  proving_step theorem app --contracts "$work/lib.contracts" "${proofs[@]}" "${source[@]}" &&
  proving_step theorem lib --sliced --unproved-module raw --contracts "$work/lib.contracts" "${proofs[@]}" "$work/lib.rt"
  proving_step verdict app "$work"/{lib,mid,app}.theorem
  proving_step verdict app "$work"/{lib,mid,app}.theorem
  step "$@" "${logic[@]}" --checked-logic "$work/lib.logic" --untracked
  step $it lib "$work/lib.rt"
  step $it mid "${on_lib[@]}" "$work/mid.rt"
! grep -aq lib::MARK "$work/app.verdict" || fail "the MIR has a static that nothing reaches"
! grep -aq zzzzzzzz "$work/app.verdict" || fail "a static that nothing reaches is linked"
# A function that nothing reaches may use what has no theorem, if its crate is sliced.
# A negative word's static needs wide pointers, though no function here does.
# A slice that takes a lower one's Copy struct also needs what its private fields hold.
# A verdict takes only what its program reaches of a sliced crate, and still checks all of that.
# Copyright 2026 Anthropic PBC
# Nothing in an unproved module may be reached, whether directly or through a bound.
# refused MESSAGE BODY
# SPDX-License-Identifier: Apache-2.0
# Takes the body of a `main` that claims to return 7.
# Takes the body of a `main` that uses `mid`.
# Takes the number that `status` promises and returns.
# The library's theorem is now of another contract than the one that `main` relies on.
# The search that words those errors doesn't read statics, so only antt refuses this one.
#!/bin/bash
#[lang = "copy"] pub trait Copy {}
#[lang = "drop"] pub trait Drop { fn drop(&mut self); }
#[lang = "prelude"] pub mod prelude {}
#[lang = "prelude"] pub mod prelude {}
[ "$(head -c 4 "$work/app.verdict" | tr -d '\0')" != $'\x7fELF' ] || fail "--mir wrote an executable"
cat > "$work/Lib.antt" << 'END'
cat > "$work/lib.rt" << 'END'
cat > "$work/mid.rt" << 'END'
cat > "$work/mid.rt" << 'END'
done
done
done
done
done
echo '#[lang = "prelude"] pub mod prelude {}
END
END
END
END
END
fail() {
fi
fn nine() -> u8 { 9 }
for call in 'lib::raw::eight()' 'lib::through(lib::raw::Eight)'; do
for crate in lib mid; do
for it in "by_ref:ByRef<'_>" by_pointer:ByPointer by_fn:ByFn; do
for it in interface codegen-interface; do
for it in interface codegen-interface; do
grep -aq lib::nine "$work/app.verdict" || fail "the MIR lacks a function that main reaches"
grep -aq zzzzzzzz "$work/app.verdict" || fail "a static that main reaches is missing"
if ! fails proving_step verdict app "$work"/{lib,app}.theorem || ! grep -q "one build" "$work/errors"; then
impl Copy for A {}
impl Copy for ByFn {}
impl Copy for ByPointer {}
impl Give for Nine { fn give(self) -> u8 { let Nine = self; nine() } }
impl lib::Drop for Loud { fn drop(&mut self) { lib::rest::unproved() } }
impl Step for u8 { const BY: isize = -1; }
impl Two for Both { fn used(&self) -> u8 { 7 } fn unused(&self) { lib::rest::unproved() } }
impl<'a> Copy for ByRef<'a> {}
library=lib
on_both=(--interface "$work/mid.interface" --codegen-interface "$work/mid.codegen-interface" "${on_lib[@]}")
on_lib+=(--contracts "$work/lib.contracts")
on_lib+=(--contracts "$work/mid.contracts")
on_lib=(--interface "$work/lib.interface" --codegen-interface "$work/lib.codegen-interface")
proofs=(--antt "Lib.antt=$work/Lib.antt")
prove_library
prove_library
prove_library() {
proving_step contracts lib "$work/lib.rt"
proving_step contracts lib "$work/lib.rt"
proving_step contracts lib "$work/lib.rt"
proving_step contracts mid "${on_lib[@]}" "$work/mid.rt"
proving_step theorem lib --sliced --contracts "$work/lib.contracts" "${proofs[@]}" "$work/lib.rt"
proving_step theorem lib --sliced --unproved-module rest --contracts "$work/lib.contracts" "$work/lib.rt"
proving_step theorem mid "${on_lib[@]}" "$work/mid.rt"
proving_step theorem mid --sliced "${on_lib[@]}" "$work/mid.rt"
proving_step theorem mid --sliced "${on_lib[@]}" "${proofs[@]}" "$work/mid.rt"
proving_step typing lib "$work/lib.theorem"
proving_step verdict app --mir "$work"/{lib,app}.theorem
proving_step() {
pub fn by_fn(_it: lib::ByFn) {}
pub fn by_pointer(_it: lib::ByPointer) {}
pub fn by_ref(_it: lib::ByRef<'_>) {}
pub fn calls() { lib::rest::unproved() }
pub fn calls_that() { calls() }
pub fn discard<T: lib::Drop>(_it: T) {}
pub fn giver() -> impl Give { Nine }
pub fn mark() -> &'static u64 { &MARK }
pub fn points() -> &'static fn() { &POINTER }
pub fn points_well() -> &'static fn() { &TWIN }
pub fn proved() {}
pub fn seven() -> u8 { 7 }
pub fn status() -> u8 ensures { result ≡ $1 } { $1 }
pub fn step<T: Step>() -> isize { T::BY }
pub fn through<T: Give>(it: T) -> u8 { it.give() }
pub fn through<T: Two>(it: &T) -> u8 { it.used() }
pub from native.List use lengths as default_tactic
pub mod raw {
pub mod rest { pub fn unproved() {} }' > "$work/lib.rt"
pub static BOTH: Both = Both;
pub struct Both;
pub struct ByFn { it: fn(A) }
pub struct ByPointer { it: *const A }
pub struct ByRef<'a> { it: &'a A }
pub struct Loud;
pub trait Give { fn give(self) -> u8; }
pub trait Step { const BY: isize; }
pub trait Two { fn used(&self) -> u8; fn unused(&self); }
refused '`mid` uses it' 'mid::seven()'
refused 'in `Rattle.mid.crate.link`' 'mid::points(); 7'
refused 'needs `lib::rest::unproved`' 'mid::calls(); 7'
refused 'needs `lib::rest::unproved`' 'mid::calls_that(); 7'
refused 'needs `lib::rest::unproved`' 'mid::discard(mid::Loud); 7'
refused 'needs `lib::rest::unproved`' 'mid::through(&mid::BOTH)'
refused() {
source "$(dirname "$0")/steps.sh"
static MARK: u64 = 0x7a7a7a7a7a7a7a7a;
static POINTER: fn() = lib::rest::unproved;
static TWIN: fn() = lib::proved;
step codegen-interface lib "$work/lib.rt"
step interface lib "$work/lib.rt"
step logic lib "${logic[@]}"
struct A { a: u8 }
struct Nine;
verdict 'lib::Give::give(lib::giver()); lib::status()'
verdict 'lib::mark(); lib::status()'
verdict 'lib::status()'
verdict 'lib::step::<u8>(); 7'
verdict 7
verdict() {
verdict_over_mid 'mid::points_well(); 7'
verdict_over_mid 'mid::seven()'
verdict_over_mid() {
write_library 7
write_library 8
write_library() {
}
}
}
}
}
}
}
}
