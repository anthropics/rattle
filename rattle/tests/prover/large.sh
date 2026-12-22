


















    #[lang = "copy"] pub trait Copy {}
    #[lang = "sync"] pub unsafe trait Sync {}
    --max-type-depth $((size + 2)) "${@:3}"
    cat "$work/errors"
    echo "expected an error with: $2"
    echo "same (record { triple = $(repeated "suc (" $i)zero$(repeated ")" $i) }) = $answer"
    exit 1
    pub fn share<T: Sync>(_value: &T) {}'
  "$RATTLE" "$1" --crate-name "$2" --library-crates lib --threads 8 --output "$work/$2.$1" \
  --antt "Lib.antt=$work/Lib.antt"
  done
  echo "$1" > "$work/app.rt"
  echo "a crate passed on the standard library's contracts"
  echo "pub struct Hidden(Inner$size); impl Copy for Hidden {}"
  echo "same _ = $answer"
  echo "struct ${1}0(u8);"
  echo '#[lang = "prelude"] pub mod prelude { pub use crate::{Copy, Sync}; }
  echo 'from RattleGenerated.Prelude use ThisTarget
  exit 1
  fi
  fn call(it: &$(repeated "W<" 13)u8$(repeated ">" 13)) -> u8 { it.a() }"
  for ((i = 0; i < $2; i++)); do printf '%s' "$1"; done
  for ((i = 0; i <= size; i++)); do echo "impl Copy for Inner$i {}"; done
  for ((i = 1; i <= $2; i++)); do echo "struct $1$i($3$1$((i - 1)));"; done
  for i in {0..7}; do
  if ! fails prove "$1" || ! grep -qF "$2" "$work/errors"; then
  impl A for u8 { fn a(&self) -> u8 { 1 } } impl B for u8 { fn b(&self) -> u8 { 2 } }
  impl<T: A + B> A for W<T> { fn a(&self) -> u8 { self.0.b() } }
  impl<T: A + B> B for W<T> { fn b(&self) -> u8 { self.0.a() } }
  local source=(--interface "$work/lib.interface" --contracts "$work/lib.contracts" "$work/app.rt")
  nested Inner $size ""
  printf 'pub fn f%s(x: u8) -> u8 ensures { result ≡ x } { x }\n' {1..400} > "$work/app.rt"
  proving_step contracts app "${source[@]}"
  proving_step contracts app --interface "$work/lib.interface" --contracts "$work/lib.contracts" "$work/app.rt"
  proving_step theorem app "${source[@]}" --contracts "$work/app.contracts" "${@:2}"
  static ROWS: [Row; 2125] = [$(seq -w 2125 | sed 's/.*/Row(b"key&", b"v&"),/')];"
  step "$@" "${logic[@]}" --checked-logic "$work/lib.logic"
  ulimit -v $((12 << 20))
# A type inside another instance of itself isn't recursive.
# Copyright 2026 Anthropic PBC
# Each default takes all the members before it, and a bound has each of its trait's methods.
# Each impl has two bounds, so the witness has 2^13 parts.
# Each of these strings is a static of its own.
# Each step is a field, a load and the place behind it.
# It holds 2^40 loans.
# Its clauses are parsed on several threads, whose stacks mustn't crowd out antt's check.
# nested NAME COUNT POINTER declares `NAME0` and so on, each of which holds the one before.
# No number in the logic stops a proof. These programs are wide or deep.
# SPDX-License-Identifier: Apache-2.0
# step STEP CRATE ARGUMENT...
# Takes a crate's source, and then the theorem step's options.
# Takes a crate's source, and words that its theorem's errors have.
# The answer has a case for each triple.
# This one has 2^48 parts.
# This one is, and its crate proves once that it is `Sync`.
#!/bin/bash
(
)
answer='record { returns = λ _. refl }'
fi
from Prim.Native.Nat use suc, zero
from Rattle.app.crate.needs use same-needs
from std.Path use refl
huge="$(repeated "Two<" 48)u8$(repeated ">" 48)"
if grep -qF Passed "$work/app.contracts"; then
mod proofs ⦃this_target : ThisTarget⦄ where
nested() {
prove "$(nested Far 32 "$(repeated "&'static " 16)") fn share(it: &Far32) { lib::share(it) }"
prove "$(nested Own 90 "&'static mut ") fn set(it: &mut Own90) { it$(repeated .0 91) = 1; }"
prove "$two fn copy(it: &$huge) -> $huge { *it }"
prove "$two fn share(it: &$huge) { lib::share(it) }"
prove "fn same(x: u8) -> u8 spec { λ run. $triple $(repeated "× $triple " 8) } { x }" \
prove "pub trait Many { $(printf 'fn m%s(&self); ' {1..200}) }"
prove "pub trait Many { $(printf 'ghost g%s: { Self → Type 0 } = { λ _. ⊤ }; ' {1..24}) } impl Many for u8 {}"
prove "struct Row(&'static [u8; 7], &'static [u8; 5]); fn get() -> &'static [u8; 5] { ROWS[7].1 }
prove "struct Two<T>(T, T); fn pass<'a>(it: $(repeated "Two<" 40)&'a mut u8$(repeated ">" 40)) -> $(repeated "Two<" 40)&'a mut u8$(repeated ">" 40) { it }"
prove "struct Wide($(repeated "u8, " $size)); fn share(it: &Wide) { lib::share(it) }"
prove "struct Wrap<T>(T); struct Ring(Wrap<&'static Ring>); fn share(it: &Wrap<Ring>) { lib::share(it) }"
prove "trait A { fn a(&self) -> u8; } trait B { fn b(&self) -> u8; } struct W<T>(T);
prove 'pub fn copy(it: &lib::Hidden) -> lib::Hidden { *it }'
prove 'struct Wrap<T>(T); struct Pair(Wrap<[u8; 2]>); fn share(it: &Wrap<Wrap<Pair>>) { lib::share(it) }'
prove() {
proving_step contracts lib "$work/lib.rt"
proving_step() {
pub same {𝓁} : (ghosts : _) → same-needs {𝓁} ghosts'
repeated() {
size=260
source "$(dirname "$0")/steps.sh"
step interface lib "$work/lib.rt"
step logic lib "${logic[@]}"
step() {
told() {
triple='partial (λ _ _. any_effects) (λ _ _. ⊤) run (λ _ x result. result ≡ x)'
two='struct Two<T>(T, T); impl<T: Copy> Copy for Two<T> {}'
{
{
}
}
}
}
}
}
} > "$work/Lib.antt"
} > "$work/lib.rt"
