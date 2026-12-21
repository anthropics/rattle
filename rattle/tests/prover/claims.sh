






























          leaving [] refl (plain_result G _ _ _ λ _. _)
          past_copies refl
          returning refl
        λ _ _ _ _ _. do
      implementing src.main [] (goal_contract main-contract none B g) nothing_known refl refl
    ! grep -qF -- "$2" "$work/errors" || [ "$(grep -c 'error: ' "$work/errors")" != "$3" ]; then
    "const FORGED: &$it = &unsafe { core::mem::transmute::<usize, $it>(8) }; pub fn forged() -> &'static $it { FORGED }
    ${below:-} "${files[@]}" "$work/app.rt" ||
    cat "$work/errors"
    echo "expected $3 errors, with: $2"
    exit 1
    files+=(--antt "$file=$work/$file")
    static EMPTY: wraps::Empty = wraps::Empty::new(); pub fn fine() -> &'static wraps::Empty { &EMPTY }" "another crate's private field" 1
  "can't name an \`isize\` const parameter" 1
  "its \`post\` can't state" 1
  "struct Lent<'a>(&'a Moves); unsafe impl Send for Lent<'_> {}"; do
  #[never_panics] pub safe fn calm();
  #[total] pub safe fn ends();
  #[unconfined] pub safe fn both() -> u8 ensures { result ≤ 2 } always io { ⊤ } ensures io { result ≡ 1 };
  $(find -L "$core/proofs" -path '*/proofs/Impls*.antt' -printf '--antt ../proofs/%P=%p\n')
  'Both-is_parametric' 1
  'claim: while m > 3 { m = 0; }
  'claim: while m > 3 { m = 0; }
  'impl Drop for T { fn drop(&mut self) {} }' 'unsafe impl Sync for T {}'; do
  'names an `isize` const parameter' 1
  'step: { prove! { ⊥ }; m = n; }
  'struct Holds(Option<Stays>); unsafe impl Send for Holds {}' \
  'struct Holds<T>(T); unsafe impl Send for Holds<Stays> {}' \
  'struct Shared(core::cell::Cell<u8>); mod loose { unsafe impl Sync for super::Shared {} }' 'another thread have a field' 1
  --antt "Lib.antt=$work/specs.antt" "$work/low.rt"
  --codegen-interface $work/core.codegen-interface --codegen-interface $work/wraps.codegen-interface"
  below=$on_wraps refused \
  done
  echo "$1" > "$work/app.rt"
  echo "ensures { (c : _) (a : _) (b : _) → $1.eat-total_if c $2 a → $1.eat-total_if c $2 b → a ≡ b }"
  fi
  for file in "${@:4}"; do
  if ! fails proving_step theorem app --interface "$work/core.interface" --contracts "$work/core.contracts" \
  let mut m = 0;
  local files=()
  m
  main-by_hand G B g _ _ _ =
  prove! { ⊤ };
  prove! { ⊤ };
  pub main-by_hand : goals.main
  pub safe fn given(length: u8) ghost n: { ℕ } requires { n ≡ 1 };
  pub safe fn plain();
  pub safe fn told() -> u8 always io { ⊤ } ensures io { result ≡ 1 };
  pub safe fn triple() -> u8 spec { λ run. partial (λ _. any_effects) (λ _. ⊤) run (λ _ result. result ≡ 1) };
  pub unsafe fn rows(it: u8) -> u8 spec rows { specs.Reads 0 it-source.name result-source.name };
  refused "$foreign struct Fine(Moves, *mut u8); unsafe impl Send for Fine {} $it" 'another thread have a field' 1
  refused "unsafe extern \"Rattle\" { type T; } $it" 'a later crate says what' 1
  step "$@" "${logic[@]}" --checked-logic "$work/core.logic"
  ⊤ -- by itself
# A closure's inferred `post` leaves out its later strings.
# A comment can't free a derived drop from its crate's mark.
# A constant can't forge a handle, though its proof is told what other private types own.
# A definition's body and its closures are held to the contract that another crate declares.
# A foreign type holds only a pointer, but it has just the markers that it lists.
# A linked type has no fields, but it may own anything.
# A static's `dyn` has the default members, and whoever borrows the static owes that each impl keeps them.
# all_equal BOUND RECEIVER
# An invariant has to mean the same of a parameter's models as of its values, even if no generated proof uses it.
# An upcast's error isn't taken for that of the crate's first goal.
# Copyright 2026 Anthropic PBC
# Either would see the parameter's bits.
# No clause sees a `Node`'s fields, and it is false that all of its values are equal.
# No file declares this proof under the name that it is exported as, so one is generated too.
# Nor are those that a program holds.
# Only a generated proof checks a prove!, so one that it doesn't reach is refused.
# Proved code relies on a marker's impl wherever it is written.
# SPDX-License-Identifier: Apache-2.0
# Takes a crate's source, words that its errors have, how many there are, and its files of proofs.
# The other error is that the block has no proof yet.
# The second loop's invariant has the name that the third claim would have.
# This closure is elaborated once for each pattern, and its claim is an ordinary goal.
#!/bin/bash
abbrev pub f {𝓁} : f-given {𝓁, _}
abbrev pub f-step {𝓁} : f-step-given {𝓁, _}
all_equal() {
arms=$(for index in $(seq 40); do echo "\"$index\" => $index,"; done)
below="--interface $work/low.interface --contracts $work/low.contracts"
below='--unproved-module loose' refused \
cat > "$work/Invariants.antt" << 'END'
cat > "$work/Lib.antt" << 'END'
cat >> "$work/Invariants.antt" << 'END'
core=$(dirname "$0")/../../library/core
done
done
done
echo '#[rust_path = "code"] extern "Rust" { type Foreign: Send + Sync; } pub struct Text(Foreign);
echo 'pub from Rattle.core.specs.Lemmas.Auto use auto as default_tactic' > "$work/Lib.antt"
echo 'pub from Rattle.core.specs.Lemmas.Auto use auto as default_tactic' > "$work/Lib.antt"
echo 'pub from Rattle.core.specs.Unsafe.Fields use Reads' > "$work/specs.antt"
echo 'unsafe extern "Rattle" {
END
END
END
f = record { claim = λ _. Unit {0}; claim-2 = λ _. Unit {0} }
f-step = record { requires = λ _. Unit {0}; ensures = λ _ _. Unit {0} }
false_claim='#[total] fn main() -> u8 { prove! { ⊥ }; 0 }'
fn gate() -> &'"'"'static (dyn Gate + Sync) { GATE }' 'goal as_dyn-pass' 1
for it in 'impl Clone for T { fn clone(&self) -> T { loop {} } } impl Copy for T {}' \
for it in 'unsafe impl Send for Stays {}' 'unsafe impl Sync for Moves {}' \
for it in wraps::Text core::ffi::RustBox; do
foreign='#[rust_path = "code"] extern "Rust" { type Stays; type Moves: Send; }'
from Rattle.app.contracts {𝓁} use main-contract
from Rattle.app.crate.given use f-step-given
from Rattle.core.specs.Lemmas.Steps.ByHand {𝓁} use plain_result
from RattleAssertions.Assertion {𝓁} use Resources
from RattleContracts.Steps use implementing
from RattleContracts.Steps {𝓁, 𝓁} use leaving
from RattleGenerated.Prelude use ThisTarget
from RattleGenerated.Prelude use ThisTarget
from RattleOwnership.Setting {𝓁} use Setting, the_declarations, the_lifetimes, the_machine, the_notes
from RattleSep.Statements.Copies {𝓁} use past_copies
from RattleSep.Statements.Known use nothing_known
from RattleSep.Statements.Steps {𝓁} use returning
from RattleSpecs.Contract {𝓁} use the_logic
from RattleSpecs.Proofs.SepScript {𝓁} use ◌>>◌
from RattleStatements.Proofs.Calls {𝓁} use goal_contract
from std.List use []
from std.Option use none
from std.Path use refl
given='#[unsafe(defines(low::given))] fn f(_size: u8)'
impl Drop for Bomb { fn drop(&mut self) panics_only_if {
impl Eat for u8 { #[total] fn eat(self, it: Node) {} }
impl Gate for Lock { ghost opens = { λ _. ⊥ }; fn pass(&self) -> u8 { 0 } }
library=core
mod _ ⦃R : Resources⦄ ⦃S : Setting⦄ where
mod invariants ⦃this_target : ThisTarget⦄ where
mod proofs {𝓁} ⦃this_target : ThisTarget⦄ where
nodes="#[derive(Clone, Copy)] pub struct Node(pub u8, pub &'static Node);
on_core=(--interface "$work/core.interface" --codegen-interface "$work/core.codegen-interface")
on_wraps="--interface $work/wraps.interface --contracts $work/wraps.contracts
printf '%s\n' 'mod Quiet' 'pub from Rattle.app.crate.proofs.Quiet use quiet as main-by_hand' > "$work/Lib.antt"
proving_step contracts core "$core/src/lib.rt" $(find -L "$core/specs" -name '*.antt' -printf '--antt %P=%p\n') \
proving_step contracts low --interface "$work/core.interface" --contracts "$work/core.contracts" \
proving_step contracts wraps "${on_core[@]}" --contracts "$work/core.contracts" "$work/wraps.rt"
proving_step() {
pub fn f(next: &'static Node) { same(&Node(0, next), &Node(1, next)) }" 'goal same-requires' 1 Lib.antt
pub fn f(shape: &dyn Shape, n: u8) -> (&dyn Still, u8) requires { n < 10 } { (shape, n + 1) }' 'for an upcast' 1 Lib.antt
pub struct Both<const N: usize> where At<N>: Has { a: <At<N> as Has>::Out, b: <At<N> as Has>::Out, ghost same: { a ≡ b } }' \
pub trait Eat { fn eat(self, it: Node); }
pub trait Two { const X: Node; const Y: Node; }"
refused "$false_claim" "$unchecked" 1 Lib.antt
refused "$false_claim" 'goal prove' 1 Lib.antt Quiet.antt
refused "$given { (|| requires { length [ 1 ] ≡ 1 } {})() }" '`length`' 1 Lib.antt
refused "$given { (|| requires { n ≡ 2 } {})() }" 'has goals' 1 Lib.antt
refused "$given { let max = 2u8; (|| requires { max 1 1 ≡ 1 } {})(); drop(max) }" '`max`' 1 Lib.antt
refused "$given { let n = 2u8; (|| requires { n ≡ 1 } {})(); drop(n) }" 'names a ghost parameter' 1 Lib.antt
refused "$nodes fn same<T>(one: &T, other: &T) requires { one.now ≡ other.now } {}
refused "$nodes pub fn f() -> impl Eat $(all_equal result-Eat result) { 0u8 }" 'goal returns' 1 Lib.antt
refused "$nodes pub fn f(it: &mut Node) ensures { it.new ≡ it.old } { it.0 = 0 }" 'goal returns' 1 Lib.antt
refused "$nodes pub fn f<T: Eat>(it: &T) $(all_equal T-Eat it.now) {}" 'goal returns' 1 Lib.antt
refused "$nodes pub fn f<T: Eat>(it: &T) { (|one: &T| -> () $(all_equal T-Eat one.now) {})(it) }" 'goal returns' 1 Lib.antt
refused "$nodes pub fn f<T: Two>() { prove! { T-Two.X ≡ T-Two.Y }; }" 'goal prove' 1 Lib.antt
refused "fn f(n: u8) -> u8 {
refused "fn f(n: u8) -> u8 { let mut m = 0; 'step: { prove! { ⊥ }; m = n; } m }" "$unchecked" 2 Invariants.antt
refused "pub fn f(text: &str) -> u8 ensures { result ≡ 0 } { let g = |it: &str| match it { $arms _ => 0 }; g(text) }" \
refused '#![never_panics] pub struct Bomb; #[derive(Drop)] pub struct Holder(Bomb);
refused '#[rust_path = "code"] extern "Rust" { type Guard: Sync; }' 'has to list `Send` too' 1
refused '#[unsafe(defines(low::both))] fn f() -> u8 { 2 }' '`low-extern-both-io` has goals' 1 Lib.antt
refused '#[unsafe(defines(low::calm))] fn f() { (|| panic!())() }' 'has goals' 1 Lib.antt
refused '#[unsafe(defines(low::ends))] fn f() { (|| loop {})() }' closure-1 1 Lib.antt
refused '#[unsafe(defines(low::plain))] fn f() { (|| { return; prove! { ⊥ }; })() }' "$unchecked" 1
refused '#[unsafe(defines(low::plain))] fn f() { return; prove! { ⊥ }; }' "$unchecked" 1
refused '#[unsafe(defines(low::plain))] fn f() { { let max = 2u8; drop(max); } prove! { max 1 1 ≡ 1 }; }' '`max`' 1 Lib.antt
refused '#[unsafe(defines(low::rows))] unsafe fn f(it: u8) -> u8 { it }' low-extern-rows-rows-by_hand 1 Lib.antt
refused '#[unsafe(defines(low::told))] fn f() -> u8 { 2 }' '`low-extern-told` has goals' 1 Lib.antt
refused '#[unsafe(defines(low::triple))] fn f() -> u8 { 2 }' '`low-extern-triple` has goals' 1 Lib.antt
refused 'fn f() { return; prove! { ⊥ }; }' "$unchecked" 1
refused 'fn f(p: (u8, u8)) { match p { (1, x) | (x, 2) if (|| { prove! { ⊥ }; true })() => {} _ => {} } }' 'goal prove' 1
refused 'pub enum Pair<T> { Apart { a: T, b: T, ghost differ: { a ≡ b → ⊥ } } }' 'Pair-is_parametric' 1
refused 'pub fn f<const K: isize>() -> u8 { let g = |x: u8| -> u8 ensures { 0 ≤ K } { x }; g(0) }' \
refused 'pub fn f<const K: isize>() { prove! { 0 ≤ K }; }' 'names an `isize` const parameter' 1
refused 'pub struct Only<T> { pub it: T, ghost alone: { (other : T) → other ≡ it } }' 'Only-is_parametric' 1
refused 'pub struct S<const K: isize>; impl<const K: isize> S<K> { pub fn f() { prove! { 0 ≤ K }; } }' \
refused 'pub trait Has { type Out; } pub struct At<const N: usize>;
refused 'pub trait Run { fn run<T: Drop>(&self, it: T) ensures { T-Drop.dropped it }; }' "method's own" 1
refused 'pub trait Still { fn rest(&mut self) ensures { self.new ≡ self.old }; } pub trait Shape: Still {}
refused 'trait Gate { ghost opens: { Self → Type 0 } = { λ _. ⊤ }; fn pass(&self) -> u8 requires { opens self.now }; }
refused 'unsafe extern "Rattle" { type T; } fn empty() where T: Sync {}' 'no proof can meet' 1
refused 'unsafe extern "Rattle" { type T; } struct Holds(T); unsafe impl Sync for Holds {}' 'another thread have a field' 1
refused() {
sed 's/^mod proofs/mod Quiet/; s/main-by_hand/quiet/' "$work/Lib.antt" > "$work/Quiet.antt"
sed -i 's/use f-step-given/use f-given, f-step-given/' "$work/Invariants.antt"
source "$(dirname "$0")/steps.sh"
static GATE: &(dyn Gate + Sync) = &SHUT;
static SHUT: Lock = Lock(0);
step codegen-interface core "$core/src/lib.rt"
step codegen-interface wraps "${on_core[@]}" "$work/wraps.rt"
step interface core "$core/src/lib.rt"
step interface low --interface "$work/core.interface" "$work/low.rt"
step interface wraps "${on_core[@]}" "$work/wraps.rt"
step logic core "${logic[@]}"
struct Lock(u8);
struct Slot(Option<Foreign>); pub struct Empty(Slot); impl Empty { pub const fn new() -> Empty { Empty(Slot(None)) } }' > "$work/wraps.rt"
unchecked='none reaches this one'
use Rattle.app.crate.goals {𝓁} as goals
use Rattle.app.crate.src
}
}
}
} { panic!() } }' '`Holder-impl-Drop-drop` has goals' 1 Lib.antt
}" "$unchecked" 2 Invariants.antt
}' > "$work/low.rt"
