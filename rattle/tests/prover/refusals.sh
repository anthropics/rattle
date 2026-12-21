#!/bin/bash
# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0

# Runs the proving steps in ways that Bazel never would, and checks that each is refused. Then it
# checks what an author is told to write.
source "$(dirname "$0")/steps.sh"
hash_library=$(dirname "$0")/../../bazel/hash_library.sh
hashes=$LOGIC_HASHES
tracking=(--untracked)
logic=("${libraries[@]}")

run() {
  "$RATTLE" "$1" --crate-name app --library-crates app --threads 8 --output "$work/$1" "${logic[@]}" --logic-hashes "$hashes" "${tracking[@]}" "${@:2}"
}

step() {
  run "$@" "$work/main.rt"
}

# Takes the words that the error has, and then the theorem step's options.
refused() {
  if ! fails step theorem --contracts "$work/contracts" "${@:2}" || ! grep -q "$1" "$work/errors"; then
    echo "expected an error with: $1"
    cat "$work/errors"
    exit 1
  fi
}

echo 'fn main() -> u8 ensures { result ≡ result } { 7 }' > "$work/main.rt"
step contracts
refused "no function's name starts with" --only nothing

echo 'fn main() -> u8 ensures { result ≡ 3 } { 7 }' > "$work/main.rt"
refused "out of date"

echo 'fn main() -> u8 requires { ⊥ } { 7 } fn other() {}' > "$work/main.rt"
step contracts
refused "may have only" --only other

# However a crate imports its own variant from its types, a clause spells the fields in order. A comment imports nothing.
for spelling in 'Rattle.app.types use '{'Oblong }; Oblong','Shape }; Shape.Oblong','Other, Shape as S }; S.Oblong'} \
  'std.List use map {- lists, types, more -} }; types.Oblong'; do
  echo "ghost { from ${spelling% *} enum Shape { Oblong { width: u8, height: u8 } } enum Other { Dot }
    fn f(width: u8, height: u8) -> Shape ensures { result ≡ ${spelling##* } height width } { Shape::Oblong { width, height } }
    fn main() {}" > "$work/main.rt"
  step contracts
  refused 'named fields in order, as in `Oblong width height`'
done
# That message also says how to name a function of the specs that is called like a variant.
refused "named like a variant has to be imported"

# A path through a module of the specs leads to that module's function, unless the module is the type's.
printf 'from Prim.Native.Nat use ℕ\nfrom std.Path use ◌≡◌\nabbrev pub Oblong : ℕ → ℕ → Type 0\nOblong a b = a ≡ a\n' > "$work/Sizes.antt"
printf 'pub mod Sizes\npub use Rattle.app.specs.Sizes as sizes\npub from Rattle.app.types use Shape as shape\n' > "$work/Specs.antt"
specs=(--antt "Lib.antt=$work/Specs.antt" --antt "Sizes.antt=$work/Sizes.antt")
shape='enum Shape { Oblong { width: u8, height: u8 } } fn main() {}'
echo "fn f(a: u8, b: u8) requires { specs.sizes.Oblong a b } {} $shape" > "$work/main.rt"
step contracts "${specs[@]}"
step theorem --contracts "$work/contracts"
echo "fn f(it: &Shape, width: u8, height: u8) requires { it.now ≡ specs.shape.Oblong height width } {} $shape" > "$work/main.rt"
step contracts "${specs[@]}"
refused "named fields in order"

# Takes a clause, and the advice that its error has.
advised() {
  echo "struct Dot; enum Shape { Dot, Line } fn f() requires { $1 } {} fn main() {}" > "$work/main.rt"
  step theorem 2> "$work/errors" || true
  grep -qF -- "$2" "$work/errors" || { cat "$work/errors"; exit 1; }
}
advised '(it : types.Dot) → ⊤' 'the type is `Dot-Type`'
advised 'List types.Dot' 'the type is `Dot-Type`'
advised 'get_elem? [ 1 ] 0 ≡ None' 'from native.List use get_elem?'

# Takes a crate's source, and the words of its error.
not_imported() {
  echo "$1 fn main() {}" > "$work/main.rt"
  if step contracts 2> "$work/errors" || ! grep -qF "$2" "$work/errors"; then
    echo "expected an error with: $2"
    cat "$work/errors"
    exit 1
  fi
}

# An import names no crate's proofs, by any spelling, and only the generics that are bound where it stands.
not_imported 'ghost { use Rattle.app.crate.proofs };' 'an import can name only `Rattle'
not_imported 'ghost { use «Rattle».app.contracts };' 'an import can name only `Rattle'
not_imported 'ghost { use Rattle-app-contracts as it };' 'expected one import'
not_imported 'trait T { ghost size: { ℕ }; ghost { use M size as it }; }' 'no member or field'
not_imported 'trait T<const N: i8> { ghost { use M N as it }; }' 'a signed or'
not_imported 'ghost { use M {m} as it }; fn f<level m>() {}' 'only the levels of the trait or impl'
not_imported 'trait T<A> { ghost { use M {A + 1} as it }; fn f() { fn g<level A>() {} } }' 'only the levels of the trait or impl'
not_imported 'struct S<const N: u8>; impl<const r#move: u8> S<r#move> { ghost { use M move as it }; }' 'a name with `r#`'
not_imported 'trait T { const r#true: u8; ghost { use M true as it }; }' 'a name with `r#`'
not_imported 'trait T<level m> { ghost { use M {m} as it }; fn f() { fn g<level m>() {} } }' 'hides one that an import'

# An import's terms see nothing of a function or an inner scope, and they get a clause's checks.
printf 'mod specs (A : Type 0) (given : A) where\nabbrev pub it : A\nit = given\n' > "$work/Specs.antt"
not_given() {
  echo "ghost { from Rattle.app.specs $1 use it }; $2 fn main() {}" > "$work/main.rt"
  step theorem --spec "Lib.antt=$work/Specs.antt" 2> "$work/errors" || true
  grep -qF "$3" "$work/errors" || { cat "$work/errors"; exit 1; }
}
not_given 'ℕ n' 'fn f(n: u8) requires { it ≡ 1 } {}' '`n` is not in scope'
not_given 'ℕ N' 'fn f<const N: u8>() requires { it ≡ 1 } {}' '`N` is not in scope'
not_given 'ℕ (suc 0)' 'mod m { ghost { from Prim.Native.Nat use suc }; fn f() requires { it ≡ 1 } {} }' '`suc` is not in scope'
not_given 'ℕ 1 + 1' 'fn f() requires { it ≡ 2 } {}' 'in parentheses'
not_given 'types.E (types.V 1 2)' 'enum E { V { a: u8, b: u8 } } fn f() requires { it ≡ it } {}' 'named fields in order'
not_given '(types.S → ℕ) (λ s. s.t.0)' 'struct S { t: ((u8, u8),) } fn f(s: S) -> S requires { it s ≡ 1 } { s }' 'tuple of one'

# A raw name hides an import of its bare form.
printf 'from Prim.Native.Nat use ℕ\nabbrev pub move : ℕ\nmove = 7\n' > "$work/Specs.antt"
for header in 'f(r#move: u8)' 'f<const r#move: u8>()'; do
  echo "ghost { from Rattle.app.specs use move }; fn $header -> u8 ensures { result ≡ move } { 7 } fn main() {}" > "$work/main.rt"
  fails step theorem --spec "Lib.antt=$work/Specs.antt"
  grep -qF '`move` is not in scope' "$work/errors"
done

# A crate's own `>` neither replaces the prelude's nor gives way to it.
printf 'from Prim.Native.Nat use ℕ\ninfix 50 ◌>◌\nabbrev pub ◌>◌ : ℕ → ℕ → Type 0\n_ > _ = ⊥\n' > "$work/Specs.antt"
echo 'ghost { from Rattle.app.specs use ◌>◌ }; fn main() ensures { 1 > 0 } {}' > "$work/main.rt"
fails step theorem --spec "Lib.antt=$work/Specs.antt"
grep -qF "already has a meaning here" "$work/errors"

# The dialect makes a method of a trait's constant.
echo 'mod m { #![dialect(Rust)] pub trait Wide { const BYTES: u8; } }
  fn f<T: m::Wide>() -> u8 ensures { result ≡ T-Wide.BYTES } { T::BYTES } fn main() {}' > "$work/main.rt"
fails step theorem
grep -qF '`BYTES` is a method' "$work/errors"

# A macro's argument is part of the contract that it writes, and a pattern would ignore it.
rules='macro_rules! m { ($n:literal) => { fn main() -> u8 ensures { result ≡ $n } { 7 } }; }'
echo "$rules m!(7);" > "$work/main.rt"
step contracts
step expand
grep -qF '{ result ≡ $n } /* $n = 7 */' "$work/expand"

echo "$rules m!(3);" > "$work/main.rt"
refused "out of date"

echo "${rules/'result ≡ $n'/'elim (Some result) [ Some $n ↦ ⊤ | _ ↦ ⊥ ]'} m!(3);" > "$work/main.rt"
fails step contracts
grep -q "match anything" "$work/errors"

# Erasing a doc comment leaves each argument with its contract.
echo "${rules/'$n:literal) => {'/'#[$doc:meta] $n:literal) => { #[$doc]'} m!(/** Seven. */ 7);" > "$work/main.rt"
step expand
grep -qF '{ result ≡ $n } /* $n = 7 */' "$work/expand"

# A rename changes the program, so the last run's files and caches don't prove it. Only a .rs root is unconfined.
echo 'mod io; fn main() -> u8 { io::anything() }' > "$work/main.rs"
echo '#[unconfined] pub fn anything() -> u8 { 7 }' > "$work/io.rt"
run contracts "$work/main.rs"
run theorem --contracts "$work/contracts" "$work/main.rs"

mv "$work/main.rs" "$work/main.rt"
refused "out of date"
step contracts
refused "may do any IO"

# A theorem step that checks the contracts itself has to repeat the last errors. Takes its options.
same_in_one_step() {
  if step theorem "$@" 2> "$work/again" || ! diff "$work/errors" "$work/again"; then
    echo "expected the same errors with no contracts step"
    exit 1
  fi
}

# Takes a crate's source, and then words that its theorem's errors have.
told() {
  echo "$1" > "$work/main.rt"
  step contracts
  refused "$2" "${proofs[@]}"
  same_in_one_step "${proofs[@]}"
  for words in "${@:3}"; do
    if ! grep -qF -- "$words" "$work/errors"; then
      echo "expected an error with: $words"
      cat "$work/errors"
      exit 1
    fi
  done
}

proofs=()
told 'trait T { fn go(&self, f: fn(u8) -> u8); }
  fn new<X: T>(x: &X, f: &fn(u8) -> u8) {}' \
  "with the default contract" "main.rt:2"

told 'fn f(a: u8) -> u8 ensures { a < result } { if a == 0 { return 1; }
  a + 1
}' \
  "has goals that proofs/ doesn't answer" \
  "no longer known: if-a-eq0" \
  "goal returns-then-a-eq0, line 1" \
  "goal returns, line 2 : ⟦a < result⟧ where a = args.a, result = args.a + 1"

told 'fn f(a: u8) -> u8 { a / 2 + 1 }' "has goals that proofs/" "found 1 error"

echo 'mod Hidden' > "$work/Root.antt"
printf 'pub f : Unit {0}\nf = tt\n' > "$work/Below.antt"
refused 'pub f. in proofs.* export it' --antt "Lib.antt=$work/Root.antt" --antt "Hidden.antt=$work/Below.antt"

echo 'pub mod Invariants' > "$work/Root.antt"
echo > "$work/Below.antt"
refused 'take no .mod. line' --antt "Lib.antt=$work/Root.antt" --antt "Invariants.antt=$work/Below.antt"

told 'pub const HALF: f64 = 0.5; fn f() ensures { types.HALF ≡ types.HALF } {}' 'lacks .HALF., since'

told '#[total] fn f(a: u8) { if a > 0 { f(a - 1) } }
  mod f { fn size() {} }' 'use the name .f-size. for both' "main.rt:1" "main.rt:2"

# Each use builds this constant anew, and no proof shows that it gets the value that was computed.
told 'static N: u8 = 1; const A: [u8; 1] = [unsafe { *(&N as *const u8) }];
  fn f() ensures { types.A ≡ [ 1 ] } {}' "lacks .A., since"

# An inherited method is unconfined if its impl is, so it hides nothing from a confined caller.
told 'trait T { fn a(&self); fn b(&self) { self.a() } } impl T for u8 { #[unconfined] fn a(&self) {} }
  fn f(x: u8) { x.b() }' "may do any IO" "main.rt:2" "found 1 error"

# An unconfined impl can't meet a bound under clauses about IO.
told 'trait T { fn a(&self); } impl T for u8 { #[unconfined] fn a(&self) {} } fn keep<X: T>(_: &X) {}
  #[unconfined] fn f(x: u8) always io { io.log ≡ io.log } { keep(&x) }' "under clauses about IO" "found 1 error"

# A clause can't call a tactic that chooses a value, even under a name that specs/ gives it.
for passed in 'search as wanted' 'assumption as wanted' 'search as ◌!◌' 'simp as wanted'; do
  echo "pub from Prim use $passed" > "$work/Specs.antt"
  for path in specs Rattle.app.specs; do
    echo "fn f() -> u8 ensures { result ≡ $path.${passed##* } } { 9 }" > "$work/main.rt"
    fails step theorem --spec "Lib.antt=$work/Specs.antt"
    grep -qF "may not be called here" "$work/errors"
  done
done

# Rewriting chooses one too, for a lemma's side condition.
echo 'fn f() -> u8 ensures { let e : ℕ → (ℕ ↔ ⊤) = λ p. ((λ _. tt), (λ _. p)) in result ≡ simp e tt } { 9 }' > "$work/main.rt"
fails step theorem
grep -qF "not in scope" "$work/errors"

# A derived method that has no generated proof is reported at its type.
printf 'pub from RattleOwnership.Formula use ftrue\n' > "$work/Specs.antt"
echo '#[lang = "prelude"] mod prelude {} #[lang = "copy"] trait Copy {} #[lang = "owns"] unsafe trait Owns {}
#[lang = "drop"] trait Drop { fn drop(&mut self); }
struct Inner(u8); impl Drop for Inner { fn drop(&mut self) {} }
#[derive(Drop)] struct Outer(Inner);
unsafe impl Owns for Outer {
  ghost Value = { ℕ };
  ghost decode = { λ _ _. 0 };
  ghost definition = { record { owned = λ _ _. specs.ftrue; lent = λ _ _ _. specs.ftrue; pinned = None } };
}' > "$work/main.rt"
fails step theorem --spec "Lib.antt=$work/Specs.antt"
grep -A1 "defines its own ownership" "$work/errors" | grep "main.rt:4"

# Such a type has one law for `Copy`.
echo '#[lang = "prelude"] mod prelude {} #[lang = "copy"] trait Copy {} #[lang = "owns"] unsafe trait Owns {}
struct Own<T>(T); impl Copy for Own<u8> {} impl Copy for Own<u16> {}
unsafe impl<T> Owns for Own<T> {
  ghost Value = { ℕ };
  ghost decode = { λ _ _. 0 };
  ghost definition = { record { owned = λ _ _. specs.ftrue; lent = λ _ _ _. specs.ftrue; pinned = None } };
}' > "$work/main.rt"
step theorem --spec "Lib.antt=$work/Specs.antt" 2> "$work/errors" || true
grep -q "only one impl" "$work/errors"

told 'trait T<level m> { fn f(&self); } fn low<X: T<0>>(x: &X) {}
fn g<level k, X: T<k>>(x: &X) { low(x) }' "main.rt:2:33" '`app::low` needs `T` at level `0`, and gets it at `k`'

told 'fn h<level l, level m>() where l >= { m + 1 }, logic l {} fn g() { h() }' \
  "needs the logic's level to be at least .𝓁 + 1."

told 'fn h<level m, level n>() where n >= { m + 1 } {} fn g<level k>() { h::<k, 0>() }' \
  'needs a level of at least .k + 1., and is given .0.'

# A function pointer's type has no variance.
varies="a lifetime that varies inside a function's type"
told "fn f<'a>(get: fn() -> &'static u8) -> fn() -> &'a u8 { get }" "$varies"
told "fn g<'a>(_: fn() -> &'a u8, _: &'a u8) {} fn f(get: fn() -> &'static u8) { let a = 1; g(get, &a) }" "$varies"

# A path ends at a `pin` field.
told 'struct S<T>(pin T); fn g<T>(_: &pin mut T) {} fn f<T>(s: &pin mut S<S<T>>) { g(&pin mut s.0.0) }' \
  "to the field first"

# The arithmetic of a macro from the Rust dialect needs a proof where plain Rattle calls it.
told 'mod m { #![dialect(Rust)] #[macro_export] macro_rules! next { ($a:expr) => { $a + 1 } } }
fn f(a: u8) -> u8 { crate::next!(a) }' "has goals that proofs/" "goal next!overflow_add-result"

proofs=(--antt "Lib.antt=$work/Lib.antt")
echo 'pub from native.List use lengths as default_tactic' > "$work/Lib.antt"
told 'fn f(a: u8) -> u8 { let half = a / 2 + 1; half + a }' \
  "has goals that its tactic doesn't prove" "goal overflow_add-result, line 1" "found 1 error" \
  "if a goal is false, fix the code"

echo 'pub from native.List use lengths as m-default_tactic' > "$work/Lib.antt"
told 'mod m { fn f(a: u8) -> u8 { a / 2 + 1 } } fn g(a: u8) -> u8 { a / 2 + 1 }' \
  '`g` has goals that proofs/' "found 1 error"

# proofs/ may answer a function that `--only` skips. That answer is checked, but no other is asked for.
answer_g() {
  printf 'from RattleGenerated.Prelude use ThisTarget\nmod proofs ⦃this_target : ThisTarget⦄ where\nuse Rattle.app.crate.needs as needs\n%s\n' \
    "pub g-$1 {𝓁} : needs.g-$1-goal {𝓁}"$'\n'"g-$1 = λ known. omega" > "$work/Lib.antt"
}

answer_g overflow_add-half
told 'fn f() {} fn g(a: u8) -> u8 { let half = a / 2 + 1; half + a }' "goal overflow_add-result"
step theorem --contracts "$work/contracts" "${proofs[@]}" --only f

answer_g overflow_add-result
refused "omega" "${proofs[@]}" --only f
proofs=()

# It may also answer the goal of a type that only skipped functions use.
echo 'struct Pair<T> { item: T, n: u8, ghost small: { n < 10 } }
fn f() {} fn g<T>(pair: &Pair<T>) -> u8 { pair.n }' > "$work/main.rt"
cat > "$work/Invariants.antt" << 'END'
from RattleGenerated.Prelude use ThisTarget
mod invariants ⦃this_target : ThisTarget⦄ where
from Rattle.app.crate.given use Pair-is_parametric-goal

pub Pair-is_parametric {𝓁} : Pair-is_parametric-goal {𝓁}
Pair-is_parametric _ _ _ _ _ = (λ it. it, λ it. it)
END
step contracts
step theorem --contracts "$work/contracts" --antt "Invariants.antt=$work/Invariants.antt" --only f

told 'struct Twins<T> { one: T, other: T, n: u8, ghost same: { one ≡ other } }
fn g<T>(twins: &Twins<T>) -> u8 { twins.n }' "Twins-is_parametric"

told 'macro_rules! twice { ($x:expr) => {{ let a = $x; a + a }} }
fn f(a: u8) -> u8 {
  let b = twice!(a);
  b + 1
}' \
  "main.rt:2:1" \
  "goal twice!overflow_add-b, line 3" \
  "goal overflow_add-result, line 4"

told 'macro_rules! hidden { () => { a } }
fn f(hidden!(): u8, hidden!(): u8, a: u8) { prove! { a ≡ 1 }; }' \
  "args : { a! : ℕ; a!2 : ℕ; a : ℕ; }"

told 'macro_rules! hidden { () => { let b = 1u8; } }
fn f() { hidden!();
  prove! { b ≡ 1 }; }' \
  "main.rt:3:12"

told 'fn f(a: u8) -> (u8, u8) { (a, a) }' "its proof needs .core."

# The same, for an error in the contracts step. It also takes the crate's specs.
told_early() {
  echo "$1" > "$work/main.rt"
  printf '%b' "${3:-}" > "$work/Specs.antt"
  if ! fails step contracts --antt "Lib.antt=$work/Specs.antt" || ! grep -q "$2" "$work/errors"; then
    echo "expected an error with: $2"
    cat "$work/errors"
    exit 1
  fi
  same_in_one_step --spec "Lib.antt=$work/Specs.antt"
}

told_early 'pub fn f(a: u8) requires { a ≡ true } {} fn g() { f(1) }' "is not a constructor"
told_early 'pub fn f() ensures { specs.P } {}' "the numeral" 'pub P : Type 0\nP = 3\n'
told_early 'fn f() {}' "this hole needs" 'P : Type 0\nP = ?\n'
told_early 'pub unsafe trait Pool { ghost id: { ℕ }; }' "each ghost member of an .unsafe trait."

# An operator from the specs can't rewrite `main`'s triple.
echo 'from RattleGenerated.Logic.OneTriple use MainRule
infix 4 ◌⋀◌
abbrev pub ◌⋀◌ {𝓁} : MainRule {𝓁} → Type 0 → MainRule {𝓁}
◌⋀◌ it _ = record it { ensures = λ _ _. Unit {0} }' > "$work/Specs.antt"
echo 'ghost { from Rattle.app.specs use ◌⋀◌ };
fn main() -> u8 spec { λ run. total (λ _. panics_only_if ⊥) (λ _. ⊤) run (λ _ result. result ≡ 1) ⋀ ⊤ } { 0 }' > "$work/main.rt"
fails step theorem --spec "Lib.antt=$work/Specs.antt"
grep -q "no operator around it" "$work/errors"

# Two of a returned type's traits have one name, counting supertraits.
shapes='pub mod flat { pub trait Shape { ghost sides: { ℕ } = { 3 }; } }
pub mod deep { pub trait Shape { ghost faces: { ℕ } = { 4 }; } }
pub trait Solid: deep::Shape {}
impl flat::Shape for u8 {} impl deep::Shape for u8 {} impl Solid for u8 {}'
sides='ensures { result-Shape.sides ≡ 3 } { 0u8 }'
told "$shapes pub fn f() -> impl flat::Shape + Solid $sides" "could mean several bounds"
told "$shapes pub fn f() -> impl flat::Shape + deep::Shape + Solid $sides" "could mean several bounds"
told "$shapes use deep::Shape; use flat::Shape as Plane; pub fn f() -> impl Plane + Solid + Shape $sides" "could mean several bounds"

# A variant can't pass for a number of its name in `types`, even one that a macro declares in a body.
hiding='macro_rules! trace { () => { { enum Hidden { OLD, NEW } } }; }' same='types.OLD ≡ types.NEW'
told "$hiding const OLD: u8 = 2; const NEW: u8 = 2; fn f() ensures { $same → ⊥ } { trace!(); }" "both a variant and a constant"
told "$hiding mod m { pub static OLD: u8 = 2; pub static NEW: u8 = 2; } use m::*; fn f() ensures { $same → ⊥ } { trace!(); }" "both a variant and a constant"
hiding='macro_rules! trace { () => { { enum Hidden { VERSION } } }; }'
told "$hiding const VERSION: u8 = 2; fn f() -> u8 ensures { types.VERSION ≡ 2 → result ≡ 1 } { trace!(); 0 }" "both a variant and a constant"
told_early "$hiding static VERSION: u8 = 2; struct S { n: u8, ghost one: { types.VERSION ≡ 2 → n ≡ 1 } } fn f() { trace!(); }" "both a variant and a constant"

# Two impls share each of these names, so it could mean either's constant.
unnamed() {
  told_early "$2 fn main() -> u8 ensures { result ≡ types.$1 } { 2 }" "has no .$1. that can be named"
}
unnamed impl-T-for-S-K 'trait T { const K: u8 = 1; } struct S; impl T for &S { const K: u8 = 2; } impl T for S {}'
unnamed impl-W-1-K 'struct W<const N: i8>; impl W<-1> { const K: u8 = 2; } impl W<1> { const K: u8 = 1; }'
unnamed impl-T-for-S-f-block-1-K 'trait T { fn f() -> u8; } struct S;
  impl T for &S { fn f() -> u8 { const K: u8 = 2; K } } impl T for S { fn f() -> u8 { const K: u8 = 1; K } }'

digit='struct Digit { n: u8, ghost small: { n < 10 } } const fn digit(n: u8) -> Digit requires { n < 10 } { Digit { n } }'
told "pub $digit pub const BIG: Digit = digit(30);" "invariants of its values" "pub BIG-constant-value-invariants"

# A static that breaks its invariant is reported once, where it is written. The other error is `digit`'s goal.
told "$digit
static BIG: Digit = digit(30);
fn f() -> &'static Digit { &BIG } fn g() -> &'static Digit { &BIG }" "invariants of its values" "main.rt:2:1" "found 2 errors"

echo 'pub const TABLE: [u8; 1] = [1];' > "$work/main.rt"
step contracts
echo 'pub const TABLE: [u8; 1] = [2];' > "$work/main.rt"
refused "out of date"

told_early 'fn main() -> u8 ensures { (P : ℕ → Type 0) → P 7 → P result } { 7 }' "where l >= 1, logic l"

# An open level is reported once, at the text that leaves it open.
told_early 'fn main() -> u8
  always io { Unit } { 7 }' "level open, so write it"
grep -q "main.rt:2:" "$work/errors"
grep -q "found 1 error" "$work/errors"
told 'fn f() {
  prove! { Unit }; }' "level open, so write it" "main.rt:2:"

told_early 'const A: u8 = { prove! { ⊥ }; 1 };' "can't have a .prove!"
told_early 'const A: u8 = 255 + 1;' "computing this constant faulted"
told 'macro_rules! hidden { () => { b } } pub fn f(hidden!(): u8) requires { b ≡ 1 } {}' "each parameter must be a name"

closures='#[lang = "prelude"] mod prelude {}
  #[lang = "copy"] trait Copy {}
  #[lang = "drop"] trait Drop { fn drop(&mut self); }
  #[lang = "fn"] trait Fn<A> { type Output; ghost pre: { Self → A → Type 0 }; fn call(&self, arguments: A) -> Self::Output; }
  #[lang = "fn_mut"] trait FnMut<A> { type Output; fn call_mut(&mut self, arguments: A) -> Self::Output; }
  #[lang = "fn_once"] trait FnOnce<A> { type Output; fn call_once(self, arguments: A) -> Self::Output; }'
told "$closures"'
  const A: u8 = { let one = || -> u8 ensures { result ≡ 2 } { 1 }; 1 };' \
  "nothing would check its clauses" "main.rt:7"
told "$closures"'
  const A: (u8, u8) = { let max = 1u8; let one = || -> u8 requires { max ≡ min } { 1 }; (max, 2) };' \
  "is not in scope" "main.rt:7"

told 'fn f(mut n: u8) -> u8 ensures { result < 9 } { while n > 9 { n = n / 2; } n }' \
  "each loop's invariant is ⊤ until Invariants.antt gives these" \
  "given loop-n" "goal returns"

told '#[total] fn f(again: bool) { if again { g() } } #[total] fn g() { f(false) }' \
  "so it needs a size" 'may call `g`, which leads back' "abbrev pub f-size" "abbrev pub g-size"

told 'fn f(n: usize) -> *const u16 { n as *const u16 }' \
  "no proof can be generated yet for a cast from a number to a pointer" \
  "main.rt:1:32" "f-by_hand"

for used in 'self.1 = *self.0' 'self.clear()'; do
  told "$closures
struct D<'a>(&'a u8, u8); impl D<'_> { fn clear(&mut self) { self.1 = 0; } }
unsafe impl<#[may_dangle] 'a> Drop for D<'a> { fn drop(&mut self) { $used; } }" \
    "a drop that uses a lifetime which it marks"
done

told 'struct S(fn(u8)); fn f(p: fn(u8)) -> S { S(p) }' \
  "when a parameter of the same type may have any" "Unconditional"

told 'fn f(p: *const u8) -> u8 { unsafe { *p } }' \
  "no rule proves this statement: this makes or follows a raw pointer" \
  "main.rt:1:38" "f-read-p {𝓁} : f-read-p-given {𝓁, _}"

told '#[thread_local] static N: u8; fn f() -> u8 { unsafe { N } }' \
  "no proof can be generated yet for a use of a thread local" "f-by_hand" "N {𝓁} : ThreadLocalItem {𝓁}"

told '#[thread_local] static N: u8;' "a thread local needs a description" "main.rt:1:1"

told "trait Pick { fn pick(a: &u8, b: &u8); }
impl Pick for u8 { fn pick<'a>(a: &'a u8, b: &'a u8) {} }
fn any<T: Pick>() {}
fn f() { any::<u8>() }" \
