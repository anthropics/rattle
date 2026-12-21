









































































































































      bash "$hash_library" "$1" "$work/$1" $paths
      cat "$work/errors"
      echo "$name $hash $paths"
      echo "expected an error with: $words"
      exit 1
    "a drop that uses a lifetime which it marks"
    "pub g-$1 {𝓁} : needs.g-$1-goal {𝓁}"$'\n'"g-$1 = λ known. omega" > "$work/Lib.antt"
    --checked-logic "$work/logic" "${tracking[@]}" "${@:3}" "$work/lib.rt"
    --interface "$work/lib.interface" --contracts "$work/lib.contracts" "$work/main.rt"
    [[ ${logic[i]} == "$1="* ]] || continue
    bash "$hash_library" "$it" "$work/$it" Lib.antt >> "$hashes"
    cat "$work/errors"
    cat "$work/errors"
    cat "$work/errors"
    cat "$work/errors"
    chmod -R u+w "$work/$1"
    cp -rL "${logic[i]#*=}" "$work/$1"
    declare_edit "$library"
    echo "-- edited" >> "$(find "$work/$1" -name '*.antt' -print -quit)"
    echo "expected $1 to fail with: $2"
    echo "expected an error with: $1"
    echo "expected an error with: $2"
    echo "expected an error with: $2"
    echo "expected the same errors with no contracts step"
    echo "fn f() -> u8 ensures { result ≡ $path.${passed##* } } { 9 }" > "$work/main.rt"
    echo 'pub T : Type 0
    else
    exit 1
    exit 1
    exit 1
    exit 1
    exit 1
    fails step theorem --spec "Lib.antt=$work/Specs.antt"
    fi
    fi
    fn f(width: u8, height: u8) -> Shape ensures { result ≡ ${spelling##* } height width } { Shape::Oblong { width, height } }
    fn main() {}" > "$work/main.rt"
    grep -qF "may not be called here" "$work/errors"
    if ! grep -qF -- "$words" "$work/errors"; then
    if [[ $name == "$1" ]]; then
    logic+=(--logic "$it=$work/$it")
    logic[i]=$1=$work/$1
    mkdir -p "$work/$it"
    refuses $name "declares another logic.*$library"
    refuses verdict "built with another logic.*$library"
    rm -rf "${work:?}/$1"
  "$RATTLE" "$1" --crate-name app --library-crates app --threads 8 --output "$work/$1" "${logic[@]}" --logic-hashes "$hashes" "${tracking[@]}" "${@:2}"
  "$RATTLE" "$1" --crate-name app --output "$work/$1" "${@:2}"
  "$RATTLE" "$1" --crate-name lib --output "$work/lib.$1" "${logic[@]}" --logic-hashes "$hashes" \
  "a method whose lifetimes differ from its trait's" "main.rt:4:10"
  "args : { a! : ℕ; a!2 : ℕ; a : ℕ; }"
  "by hand f-step :"
  "by hand f-step :"
  "each loop's invariant is ⊤ until Invariants.antt gives these" \
  "given loop-n" "goal returns"
  "goal overflow_add-result, line 4"
  "goal returns, line 2 : ⟦a < result⟧ where a = args.a, result = args.a + 1"
  "goal returns-then-a-eq0, line 1" \
  "goal twice!overflow_add-b, line 3" \
  "has goals that its tactic doesn't prove" "goal overflow_add-result, line 1" "found 1 error" \
  "has goals that proofs/ doesn't answer" \
  "if a goal is false, fix the code"
  "is not in scope" "main.rt:7"
  "it can't be proved by hand on its own, since it returns"
  "main.rt:1:32" "f-by_hand"
  "main.rt:1:38" "f-read-p {𝓁} : f-read-p-given {𝓁, _}"
  "main.rt:2:1" \
  "main.rt:3:12"
  "needs the logic's level to be at least .𝓁 + 1."
  "no longer known: if-a-eq0" \
  "no proof can be generated yet for a cast from a number to a pointer" \
  "no proof can be generated yet for a use of a thread local" "f-by_hand" "N {𝓁} : ThreadLocalItem {𝓁}"
  "no rule proves this statement: this makes or follows a raw pointer" \
  "nothing would check its clauses" "main.rt:7"
  "so it needs a size" 'may call `g`, which leads back' "abbrev pub f-size" "abbrev pub g-size"
  "to the field first"
  "when a parameter of the same type may have any" "Unconditional"
  "with the default contract" "main.rt:2"
  #[lang = "copy"] trait Copy {}
  #[lang = "drop"] trait Drop { fn drop(&mut self); }
  #[lang = "fn"] trait Fn<A> { type Output; ghost pre: { Self → A → Type 0 }; fn call(&self, arguments: A) -> Self::Output; }
  #[lang = "fn_mut"] trait FnMut<A> { type Output; fn call_mut(&mut self, arguments: A) -> Self::Output; }
  #[lang = "fn_once"] trait FnOnce<A> { type Output; fn call_once(self, arguments: A) -> Self::Output; }'
  #[unconfined] fn f(x: u8) always io { io.log ≡ io.log } { keep(&x) }' "under clauses about IO" "found 1 error"
  '`g` has goals that proofs/' "found 1 error"
  'needs a level of at least .k + 1., and is given .0.'
  'std.List use map {- lists, types, more -} }; types.Oblong'; do
  [ $status = 1 ] && grep -q "$1" "$work/errors"
  [[ $library != RattleSwapping ]] || is_the_compilers=false
  a + 1
  add_library $name
  always io { Unit } { 7 }' "level open, so write it"
  b + 1
  cat "$LOGIC_HASHES" > "$hashes"
  const A: (u8, u8) = { let max = 1u8; let one = || -> u8 requires { max ≡ min } { 1 }; (max, 2) };' \
  const A: u8 = { let one = || -> u8 ensures { result ≡ 2 } { 1 }; 1 };' \
  done
  done
  done
  done
  done
  done < "$LOGIC_HASHES" > "$hashes"
  echo "$1 fn main() -> u8 { used() }" > "$work/main.rt"
  echo "$1 fn main() {}" > "$work/main.rt"
  echo "$1" > "$work/main.rt"
  echo "$1" > "$work/main.rt"
  echo "$2" > "$work/lib.rt"
  echo "fn main() {} $2" > "$work/main.rt"
  echo "ghost { from ${spelling% *} enum Shape { Oblong { width: u8, height: u8 } } enum Other { Dot }
  echo "ghost { from Rattle.app.specs $1 use it }; $2 fn main() {}" > "$work/main.rt"
  echo "ghost { from Rattle.app.specs use move }; fn $header -> u8 ensures { result ≡ move } { 7 } fn main() {}" > "$work/main.rt"
  echo "pub from Prim use $passed" > "$work/Specs.antt"
  echo "struct Dot; enum Shape { Dot, Line } fn f() requires { $1 } {} fn main() {}" > "$work/main.rt"
  edit_library "$library"
  fails step theorem --spec "Lib.antt=$work/Specs.antt"
  fails step theorem --tests
  fi
  fi
  fi
  fi
  fi
  fi
  fn f() ensures { types.A ≡ [ 1 ] } {}' "lacks .A., since"
  fn f(x: u8) { x.b() }' "may do any IO" "main.rt:2" "found 1 error"
  fn f<T: m::Wide>() -> u8 ensures { result ≡ T-Wide.BYTES } { T::BYTES } fn main() {}' > "$work/main.rt"
  fn new<X: T>(x: &X, f: &fn(u8) -> u8) {}' \
  for i in "${!logic[@]}"; do
  for it; do
  for name in logic contracts theorem typing verdict; do
  for path in specs Rattle.app.specs; do
  for words in "${@:3}"; do
  ghost decode = { λ _ _. 0 };
  ghost decode = { λ _ _. 0 };
  ghost definition = { record { owned = λ _ _. specs.ftrue; lent = λ _ _ _. specs.ftrue; pinned = None } };
  ghost definition = { record { owned = λ _ _. specs.ftrue; lent = λ _ _ _. specs.ftrue; pinned = None } };
  ghost Value = { ℕ };
  ghost Value = { ℕ };
  grep -q "$1" "$work/errors"
  grep -qF "$3" "$work/errors" || { cat "$work/errors"; exit 1; }
  grep -qF '`move` is not in scope' "$work/errors"
  grep -qF -- "$2" "$work/errors" || { cat "$work/errors"; exit 1; }
  hashes=$work/hashes
  if ! fails run "$1" "${@:3}" || ! grep -q "$2" "$work/errors"; then
  if ! fails step contracts --antt "Lib.antt=$work/Specs.antt" || ! grep -q "$2" "$work/errors"; then
  if ! fails step theorem --contracts "$work/contracts" "${@:2}" || ! grep -q "$1" "$work/errors"; then
  if $is_the_compilers; then
  if step contracts 2> "$work/errors" || ! grep -qF "$2" "$work/errors"; then
  if step theorem "$@" 2> "$work/again" || ! diff "$work/errors" "$work/again"; then
  impl T for &S { fn f() -> u8 { const K: u8 = 2; K } } impl T for S { fn f() -> u8 { const K: u8 = 1; K } }'
  let b = twice!(a);
  local status=0
  logic=("${real[@]}" --logic "$1=$work/added") hashes=$work/hashes
  logic=("${real[@]}" --logic "Moved=$work/moved") hashes=$work/hashes
  logic=("${real[@]}") hashes=$LOGIC_HASHES
  logic=("${real[@]}") hashes=$work/hashes
  mod f { fn size() {} }' 'use the name .f-size. for both' "main.rt:1" "main.rt:2"
  mv "$work/$file" "$work/original"
  mv "$work/original" "$work/$file"
  printf "$1" > "$work/moved/Lib.antt"
  printf '%b' "${3:-}" > "$work/Specs.antt"
  printf 'from RattleGenerated.Prelude use ThisTarget\nmod proofs ⦃this_target : ThisTarget⦄ where\nuse Rattle.app.crate.needs as needs\n%s\n' \
  prove! { b ≡ 1 }; }' \
  prove! { Unit }; }' "level open, so write it" "main.rt:2:"
  refused "$2" "${proofs[@]}"
  refused 'named fields in order, as in `Oblong width height`'
  refuses $name 'no contracts have `lib::new`' \
  refuses contracts "can't be named" "$work/main.rt"
  refuses contracts "logic is out of date" --checked-logic "$work/logic" "$work/main.rt"
  refuses verdict "doesn't cover .*extra/$unlisted"
  refuses verdict "out of date, since .*$file" "$work/typing"
  refuses verdict "out of date, since .*$file" "$work/typing"
  rm "$work/extra/$unlisted"
  run "$@" "$work/main.rt"
  run verdict "$work/theorem"
  same_in_one_step "${proofs[@]}"
  same_in_one_step --spec "Lib.antt=$work/Specs.antt"
  step contracts
  step contracts
  step theorem
  step theorem
  step theorem --contracts "$work/contracts" --max-type-depth 0 2> "$work/errors" || status=$?
  step theorem --spec "Lib.antt=$work/Specs.antt" 2> "$work/errors" || true
  step theorem 2> "$work/errors" || true
  told "$closures
  told_early "$2 fn main() -> u8 ensures { result ≡ types.$1 } { 2 }" "has no .$1. that can be named"
  touch "$work/extra/$unlisted"
  use_real_logic
  while read -r name hash paths; do
  { cat "$LOGIC_HASHES"; bash "$hash_library" "$1" "$work/added" Lib.antt; } > "$hashes"
  { cat "$LOGIC_HASHES"; bash "$hash_library" Moved "$work/moved" Lib.antt X.antt; } > "$hashes"
  { cat "$work/original"; echo; } > "$work/$file"
# A build may declare an edit to any other library, but the real logic then refuses that build's files.
# A checked logic serves only the files that it was made from. Here a name moves from a module to a field.
# A clause can't call a tactic that chooses a value, even under a name that specs/ gives it.
# A crate's own `>` neither replaces the prelude's nor gives way to it.
# A derived method that has no generated proof is reported at its type.
# A file from a longer list is refused, and so is a folder with a file that the list leaves out.
# A foreign function has no proof, so a program that calls one gets no verdict.
# A function pointer's type has no variance.
# A library's theorem assumes what its author says of a thread local, so its type check tests that.
# A macro's argument is part of the contract that it writes, and a pattern would ignore it.
# A path ends at a `pin` field.
# A path through a module of the specs leads to that module's function, unless the module is the type's.
# A proof also rests on its dependencies' specs, even once their contracts are made again.
# A raw name hides an import of its bare form.
# A rename changes the program, so the last run's files and caches don't prove it. Only a .rs root is unconfined.
# A static that breaks its invariant is reported once, where it is written. The other error is `digit`'s goal.
# A step needs every library that is declared, and every one that is the compiler's.
# A test of a function with `io` clauses needs its own, and owes that function's `requires io`.
# A theorem step that checks the contracts itself has to repeat the last errors. Takes its options.
# A trait's method can't have them, so it isn't told to add one.
# A variant can't pass for a number of its name in `types`, even one that a macro declares in a body.
# A zero byte in a file would let text move to its neighbor under the same hash.
# All the steps for one program need the same limits, and a theorem says how much depth it needs.
# An added library can't stand in for any other, nor give an unlisted axiom.
# An import names no crate's proofs, by any spelling, and only the generics that are bound where it stands.
# An import's terms see nothing of a function or an inner scope, and they get a clause's checks.
# An inherited method is unconfined if its impl is, so it hides nothing from a confined caller.
# An invariant above the logic's level is the author's to mend.
# An open level is reported once, at the text that leaves it open.
# An operator from the specs can't rewrite `main`'s triple.
# An ordinary build's contracts can't cite what is for tests.
# An unconfined impl can't meet a bound under clauses about IO.
# An unproved executable gets no verdict, and the last run's doesn't stay.
# At another type it could freeze what the source shares, even if that has the same bytes.
# By hand, a step refuses a file whose sources have changed, even if the MIR hasn't.
# checks what an author is told to write.
# Copyright 2026 Anthropic PBC
# Declaring its clauses makes a labeled block one that is proved by hand.
# Each step refuses a library that isn't as declared. Declaring it doesn't help if it is the compiler's.
# Each thread gets room for the proved thread locals alone.
# Each use builds this constant anew, and no proof shows that it gets the value that was computed.
# Erasing a doc comment leaves each argument with its contract.
# Finding a supertrait's impl takes one step of depth.
# However a crate imports its own variant from its types, a clause spells the fields in order. A comment imports nothing.
# It may also answer the goal of a type that only skipped functions use.
# Leaving a module unproved leaves out nothing else.
# No depth helps a proof that cites what the logic lacks, so that error still blames the generator.
# No proof may rest on an axiom of its own.
# Nothing is assumed of an unsafe one until it says when it may be called, so only unproved code can call it.
# Only layouts show that this type contains itself, and no step of a proof makes them.
# Only what main reaches is compiled.
# proofs/ may answer a function that `--only` skips. That answer is checked, but no other is asked for.
# Rewriting chooses one too, for a lemma's side condition.
# Runs the proving steps in ways that Bazel never would, and checks that each is refused. Then it
# SPDX-License-Identifier: Apache-2.0
# Such a type has one law for `Copy`.
# Takes a clause, and the advice that its error has.
# Takes a crate's source, and the words of its error.
# Takes a crate's source, and then words that its theorem's errors have.
# Takes a name for the library in $work/added.
# Takes a step of a dependency, its source, and any options.
# Takes a step, the words that its error has, and then its arguments.
# Takes the words that the error has, and then the theorem step's options.
# Tests and their helpers are proved like any function, though not by the crate's ordinary theorem.
# That message also says how to name a function of the specs that is called like a variant.
# The arithmetic of a macro from the Rust dialect needs a proof where plain Rattle calls it.
# The dialect makes a method of a trait's constant.
# The same, for an error in the contracts step. It also takes the crate's specs.
# Two impls share each of these names, so it could mean either's constant.
# Two libraries in another order are another logic.
# Two of a returned type's traits have one name, counting supertraits.
# Uses a copy of a library that differs by one comment.
# Uses a list that has that copy's hash.
# With no depth at all, the error may blame the generator.
#!/bin/bash
#[derive(Drop)] struct Outer(Inner);
#[lang = "drop"] trait Drop { fn drop(&mut self); }
[[ ! -e $work/verdict ]]
abbrev pub COUNT {𝓁} : ThreadLocalItem {𝓁}
abbrev pub f {𝓁} : f-given {𝓁, _}
abbrev pub f-step {𝓁} : f-step-given {𝓁, _}
abbrev pub status : ℕ
abbrev pub ◌⋀◌ {𝓁} : MainRule {𝓁} → Type 0 → MainRule {𝓁}
add_library Added
add_library RattleLinux
add_library() {
advised '(it : types.Dot) → ⊤' 'the type is `Dot-Type`'
advised 'get_elem? [ 1 ] 0 ≡ None' 'from native.List use get_elem?'
advised 'List types.Dot' 'the type is `Dot-Type`'
advised() {
answer_g overflow_add-half
answer_g overflow_add-result
answer_g() {
axiom anything : ⊥
below=(--interface "$work/lib.interface" --contracts "$work/lib.contracts")
blamed "^error: compiler bug"
blamed "larger .--max-type-depth"
blamed() {
calls='mod calls { fn close_any(it: u32) { unsafe { crate::close(it) } } }'
cat > "$work/Invariants.antt" << 'END'
cat > "$work/Invariants.antt" << 'END'
cat > "$work/Invariants.antt" << 'END'
cat > "$work/Invariants.antt" << 'END'
cat > "$work/Lib.antt" << 'END'
cat > "$work/main.rt" << 'END'
cat > "$work/Proofs.antt" << 'END'
cat > "$work/Specs.antt" << 'END'
closures='#[lang = "prelude"] mod prelude {}
cmp "$work/verdict" "$work/small"
compile link --unproved "$work/object"
compile object --baseline "$work/main.rt"
compile object --baseline "$work/main.rt"
compile() {
COUNT = record { type = λ _. Scalar (Ty.int u8); model = number 0; value = λ _. Value.int u8 (pos 0) }
cp "$work/main.rt" "$work/program.rt"
cp "$work/program.rt" "$work/main.rt"
cp "$work/verdict" "$work/small"
declare_edit RattleChecker
declare_edit RattleReordering
declare_edit() {
declare_moved 'pub mod X\n'
declare_moved 'pub record X : Type 1 where\n  pub T : Type 0\n'
declare_moved() {
declare_order First
declare_order First Between Second
declare_order First Second
declare_order First Second
declare_order Second
declare_order Second First
declare_order() {
dependency contracts '' --antt "Lib.antt=$work/Specs.antt"
dependency contracts '' --antt "Lib.antt=$work/Specs.antt"
dependency contracts 'pub fn old() {}'
dependency interface ''
dependency interface 'pub fn new() {}'
dependency() {
digit='struct Digit { n: u8, ghost small: { n < 10 } } const fn digit(n: u8) -> Digit requires { n < 10 } { Digit { n } }'
done
done
done
done
done
done
done
done
done
echo "$rules m!(3);" > "$work/main.rt"
echo "$rules m!(7);" > "$work/main.rt"
echo "${rules/'$n:literal) => {'/'#[$doc:meta] $n:literal) => { #[$doc]'} m!(/** Seven. */ 7);" > "$work/main.rt"
echo "${rules/'result ≡ $n'/'elim (Some result) [ Some $n ↦ ⊤ | _ ↦ ⊥ ]'} m!(3);" > "$work/main.rt"
echo "fn f(a: u8, b: u8) requires { specs.sizes.Oblong a b } {} $shape" > "$work/main.rt"
echo "fn f(it: &Shape, width: u8, height: u8) requires { it.now ≡ specs.shape.Oblong height width } {} $shape" > "$work/main.rt"
echo "unsafe extern \"C\" { fn close(it: u32) requires { 2 < it }; } $calls" > "$work/main.rt"
echo "unsafe extern \"C\" { fn close(it: u32); } $calls" > "$work/main.rt"
echo '#[lang = "prelude"] mod prelude {} #[lang = "copy"] trait Copy {} #[lang = "owns"] unsafe trait Owns {}
echo '#[lang = "prelude"] mod prelude {} #[lang = "copy"] trait Copy {} #[lang = "owns"] unsafe trait Owns {}
echo '#[path = "named.in"] mod inner;' > "$work/outer.rs"
echo '#[test] fn is_erased() {}' > "$work/other.rt"
echo '#[thread_local] static COUNT: u8;' > "$work/main.rt"
echo '#[unconfined] pub fn anything() -> u8 { 7 }' > "$work/io.rt"
echo '// after' > "$work/named.in"
echo '// before' > "$work/named.in"
echo 'after' > "$work/note.txt"
echo 'axiom pub anything : ⊥' > "$work/added/Lib.antt"
echo 'before' > "$work/note.txt"
echo 'fn f() -> u8 ensures { let e : ℕ → (ℕ ↔ ⊤) = λ p. ((λ _. tt), (λ _. p)) in result ≡ simp e tt } { 9 }' > "$work/main.rt"
echo 'fn main() -> u8 ensures { result ≡ 3 } { 7 }' > "$work/main.rt"
echo 'fn main() -> u8 ensures { result ≡ ForTests.status } { 7 }' > "$work/main.rt"
echo 'fn main() -> u8 ensures { result ≡ result } { 7 }' > "$work/main.rt"
echo 'fn main() -> u8 requires { ⊥ } { 7 } fn other() {}' > "$work/main.rt"
echo 'fn main() -> u8 { 7 }' > "$work/main.rt"
echo 'fn main() -> u8 { 7 }' > "$work/main.rt"
echo 'fn main() -> u8 { 7 }' > "$work/main.rt"
echo 'fn main() -> u8 { 7 }' > "$work/main.rt"
echo 'fn used() -> u8 { 8 } fn main() -> u8 { used() }' > "$work/main.rt"
echo 'from RattleGenerated.Logic.OneTriple use MainRule
echo 'ghost { from Rattle.app.specs use ◌>◌ }; fn main() ensures { 1 > 0 } {}' > "$work/main.rt"
echo 'ghost { from Rattle.app.specs use ◌⋀◌ };
echo 'macro_rules! include_str { ($path:literal) => { builtin # include_str }; }
echo 'mod Hidden' > "$work/Root.antt"
echo 'mod io; fn main() -> u8 { io::anything() }' > "$work/main.rs"
echo 'mod m { #![dialect(Rust)] pub trait Wide { const BYTES: u8; } }
echo 'mod outer; fn main() {}' > "$work/main.rt"
echo 'mod rest { #[thread_local] static COUNT: u8; pub fn count() -> u8 { unsafe { *&COUNT } } }
echo 'mod rest { pub fn other() {} }
echo 'pub const TABLE: [u8; 1] = [1];' > "$work/main.rt"
echo 'pub const TABLE: [u8; 1] = [2];' > "$work/main.rt"
echo 'pub from Added use anything' > "$work/Specs.antt"
echo 'pub from native.List use lengths as default_tactic' > "$work/Lib.antt"
echo 'pub from native.List use lengths as m-default_tactic' > "$work/Lib.antt"
echo 'pub mod Invariants' > "$work/Root.antt"
echo 'pub struct Count(u8); #[thread_local] static COUNT: Count;' > "$work/main.rt"
echo 'pub struct S; impl S { pub fn f() -> u8 ensures { result ≡ 3 } { 7 } }' > "$work/main.rt"
echo 'struct In(u8); struct Out(In); fn main() -> u8 { let Out(In(it)) = Out(In(7)); it }' > "$work/main.rt"
echo 'struct Pair<T> { item: T, n: u8, ghost small: { n < 10 } }
echo 'trait A { fn a(&self) -> u8; } trait B: A { fn b(&self) -> u8 { self.a() } }
echo 'trait Family { type Member; } struct Holder<T: Family>(T::Member);
echo 'unsafe extern "C" { safe fn getpid(); } fn main() -> u8 { getpid(); 7 }' > "$work/main.rt"
echo > "$work/Below.antt"
echo >> "$work/Specs.antt"
echo >> "$work/Specs.antt"
edit_library RattleChecker
edit_library RattleReordering
edit_library() {
END
END
END
END
END
END
END
END
f = record { loop-n = λ _. (A : Type 0) → A → A }
f-step = record { requires = λ _. Unit {0}; ensures = λ _ _. Unit {0} }
fails step contracts
fails step contracts --antt "ForTests.antt=$work/ForTests.antt"
fails step theorem
fails step theorem
fails step theorem --spec "Lib.antt=$work/Specs.antt"
fails step theorem --spec "Lib.antt=$work/Specs.antt"
fails step theorem --spec "Lib.antt=$work/Specs.antt"
files=(--spec "Lib.antt=$work/Specs.antt" --antt "Lib.antt=$work/Proofs.antt")
first='#[cfg(test)] fn first() requires io { [] ≡ io.old } always io { ⊤ } {}'
fn any<T: Pick>() {}
fn f() -> &'static Digit { &BIG } fn g() -> &'static Digit { &BIG }" "invariants of its values" "main.rt:2:1" "found 2 errors"
fn f() { any::<u8>() }" \
fn f() { hidden!();
fn f() {} fn g<T>(pair: &Pair<T>) -> u8 { pair.n }' > "$work/main.rt"
fn f(a: u8) -> u8 {
fn f(a: u8) -> u8 { crate::next!(a) }' "has goals that proofs/" "goal next!overflow_add-result"
fn f(hidden!(): u8, hidden!(): u8, a: u8) { prove! { a ≡ 1 }; }' \
fn g<level k, X: T<k>>(x: &X) { low(x) }' "main.rt:2:33" '`app::low` needs `T` at level `0`, and gets it at `k`'
fn g<T>(twins: &Twins<T>) -> u8 { twins.n }' "Twins-is_parametric"
fn main() -> u8 ensures { result ≡ specs.status } { 7 }
fn main() -> u8 spec { λ run. total (λ _. panics_only_if ⊥) (λ _. ⊤) run (λ _ result. result ≡ 1) ⋀ ⊤ } { 0 }' > "$work/main.rt"
fn main() -> u8 { 7 }' > "$work/main.rt"
fn main() {}' > "$work/main.rt"
for file in main.rt other.rt Specs.antt Proofs.antt; do
for header in 'f(r#move: u8)' 'f<const r#move: u8>()'; do
for library in $(cut -d ' ' -f 1 "$LOGIC_HASHES"); do
for name in contracts theorem; do
for name in Prim Rattle Rattle-app-contracts RattleLinux.SystemCalls; do
for passed in 'search as wanted' 'assumption as wanted' 'search as ◌!◌' 'simp as wanted'; do
for spelling in 'Rattle.app.types use '{'Oblong }; Oblong','Shape }; Shape.Oblong','Other, Shape as S }; S.Oblong'} \
for unlisted in Sub.antt Sub/Other.antt Sub/Other.iantt Sub/antt-project.json; do
for used in 'self.1 = *self.0' 'self.clear()'; do
from Prim.Native.Nat use ℕ
from Rattle.app.crate.given use f-given
from Rattle.app.crate.given use f-step-given
from Rattle.app.crate.given use Pair-is_parametric-goal
from Rattle.app.crate.needs use main-needs
from Rattle.app.crate.needs use main-needs
from RattleDescriptions.ThreadLocal use ThreadLocalItem
from RattleGenerated.Prelude use ThisTarget
from RattleGenerated.Prelude use ThisTarget
from RattleGenerated.Prelude use ThisTarget
from RattleGenerated.Prelude use ThisTarget
from RattleGenerated.Prelude use ThisTarget
from RattleIntegers.Integer use pos
from RattleLanguage.Syntax use Ty, u8
from RattleLanguage.Value use Value
from RattleOwnership.Builtin use Scalar
from RattleOwnership.Model use number
from std.Path use refl
grep -A1 "defines its own ownership" "$work/errors" | grep "main.rt:4"
grep -q "^error.*ForTests" "$work/errors"
grep -q "found 1 error" "$work/errors"
grep -q "main.rt:2:" "$work/errors"
grep -q "match anything" "$work/errors"
grep -q "no operator around it" "$work/errors"
grep -q "only one impl" "$work/errors"
grep -qF "already has a meaning here" "$work/errors"
grep -qF "main.rt:1:21" "$work/errors"
grep -qF "not in scope" "$work/errors"
grep -qF '`BYTES` is a method' "$work/errors"
grep -qF '{ result ≡ $n } /* $n = 7 */' "$work/expand"
grep -qF '{ result ≡ $n } /* $n = 7 */' "$work/expand"
hash_library=$(dirname "$0")/../../bazel/hash_library.sh
hashes=$LOGIC_HASHES
head -n 1 "$LOGIC_HASHES" > "$hashes"
hiding='macro_rules! trace { () => { { enum Hidden { OLD, NEW } } }; }' same='types.OLD ≡ types.NEW'
hiding='macro_rules! trace { () => { { enum Hidden { VERSION } } }; }'
impl A for u8 { fn a(&self) -> u8 { 7 } } impl B for u8 {}' > "$work/main.rt"
impl flat::Shape for u8 {} impl deep::Shape for u8 {} impl Solid for u8 {}'
impl Pick for u8 { fn pick<'a>(a: &'a u8, b: &'a u8) {} }
impl<T> Family for Next<T> { type Member = Grows<Next<T>>; }
infix 4 ◌⋀◌
is_out_of_date
is_out_of_date
is_out_of_date
is_out_of_date() {
is_the_compilers=true
link_pruned 'fn used() -> u8 { 7 } pub struct S(u8); pub fn unused() -> S { S(used()) }'
link_pruned 'fn used() -> u8 { 7 }'
link_pruned() {
logic=("${libraries[@]}")
logic=("${real[@]:0:2}") hashes=$work/hashes
logic=("${real[@]}" "${real[@]: -2}")
logic=("${real[@]}" --logic "Extra=$work/extra")
macro_rules! note { () => { include_str!("note.txt") }; }
main = record { returns = λ _. absurd anything }
main = record { returns = λ _. refl }
mkdir -p "$work/added"
mkdir -p "$work/extra/Sub"
mkdir -p "$work/moved"
mod invariants ⦃this_target : ThisTarget⦄ where
mod invariants ⦃this_target : ThisTarget⦄ where
mod invariants ⦃this_target : ThisTarget⦄ where
mod other;
mod proofs ⦃this_target : ThisTarget⦄ where
mod proofs ⦃this_target : ThisTarget⦄ where
mv "$work/main.rs" "$work/main.rt"
not_given '(types.S → ℕ) (λ s. s.t.0)' 'struct S { t: ((u8, u8),) } fn f(s: S) -> S requires { it s ≡ 1 } { s }' 'tuple of one'
not_given 'types.E (types.V 1 2)' 'enum E { V { a: u8, b: u8 } } fn f() requires { it ≡ it } {}' 'named fields in order'
not_given 'ℕ (suc 0)' 'mod m { ghost { from Prim.Native.Nat use suc }; fn f() requires { it ≡ 1 } {} }' '`suc` is not in scope'
not_given 'ℕ 1 + 1' 'fn f() requires { it ≡ 2 } {}' 'in parentheses'
not_given 'ℕ n' 'fn f(n: u8) requires { it ≡ 1 } {}' '`n` is not in scope'
not_given 'ℕ N' 'fn f<const N: u8>() requires { it ≡ 1 } {}' '`N` is not in scope'
not_given() {
not_imported 'ghost { use M {m} as it }; fn f<level m>() {}' 'only the levels of the trait or impl'
not_imported 'ghost { use Rattle-app-contracts as it };' 'expected one import'
not_imported 'ghost { use Rattle.app.crate.proofs };' 'an import can name only `Rattle'
not_imported 'ghost { use «Rattle».app.contracts };' 'an import can name only `Rattle'
not_imported 'struct S<const N: u8>; impl<const r#move: u8> S<r#move> { ghost { use M move as it }; }' 'a name with `r#`'
not_imported 'trait T { const r#true: u8; ghost { use M true as it }; }' 'a name with `r#`'
not_imported 'trait T { ghost size: { ℕ }; ghost { use M size as it }; }' 'no member or field'
not_imported 'trait T<A> { ghost { use M {A + 1} as it }; fn f() { fn g<level A>() {} } }' 'only the levels of the trait or impl'
not_imported 'trait T<const N: i8> { ghost { use M N as it }; }' 'a signed or'
not_imported 'trait T<level m> { ghost { use M {m} as it }; fn f() { fn g<level m>() {} } }' 'hides one that an import'
not_imported() {
Pair-is_parametric _ _ _ _ _ = (λ it. it, λ it. it)
printf '\0' > "$work/extra/zero"
printf 'abbrev pub T : Type 0\nT = Unit {0}\n' > "$work/moved/X.antt"
printf 'from Prim.Native.Nat use ℕ\nabbrev pub move : ℕ\nmove = 7\n' > "$work/Specs.antt"
printf 'from Prim.Native.Nat use ℕ\nabbrev pub status : ℕ\nstatus = 7\n' > "$work/ForTests.antt"
printf 'from Prim.Native.Nat use ℕ\nfrom std.Path use ◌≡◌\nabbrev pub Oblong : ℕ → ℕ → Type 0\nOblong a b = a ≡ a\n' > "$work/Sizes.antt"
printf 'from Prim.Native.Nat use ℕ\ninfix 50 ◌>◌\nabbrev pub ◌>◌ : ℕ → ℕ → Type 0\n_ > _ = ⊥\n' > "$work/Specs.antt"
printf 'mod specs (A : Type 0) (given : A) where\nabbrev pub it : A\nit = given\n' > "$work/Specs.antt"
printf 'pub f : Unit {0}\nf = tt\n' > "$work/Below.antt"
printf 'pub from RattleOwnership.Formula use ftrue\n' > "$work/Specs.antt"
printf 'pub mod Sizes\npub use Rattle.app.specs.Sizes as sizes\npub from Rattle.app.types use Shape as shape\n' > "$work/Specs.antt"
proofs=()
proofs=()
proofs=(--antt "Invariants.antt=$work/Invariants.antt")
proofs=(--antt "Lib.antt=$work/Lib.antt")
proofs=(--antt "Lib.antt=$work/Lib.antt")
pub fn rest() { fn inner() -> u8 ensures { result ≡ 3 } { 7 } }' > "$work/main.rt"
pub main {𝓁} : main-needs {𝓁}
pub main {𝓁} : main-needs {𝓁}
pub mod deep { pub trait Shape { ghost faces: { ℕ } = { 4 }; } }
pub Pair-is_parametric {𝓁} : Pair-is_parametric-goal {𝓁}
pub trait Solid: deep::Shape {}
real=("${logic[@]}")
refused "2 < it"
refused "and not both" "${files[@]}"
refused "app::close.*foreign and unsafe"
refused "at the type that is written here" --antt "Invariants.antt=$work/Invariants.antt"
refused "isn't a module" --unproved-module rest
refused "isn't a module" --unproved-module rest::inner
refused "may do any IO"
refused "may have only" --only other
refused "named fields in order"
refused "named like a variant has to be imported"
refused "named.in has changed"
refused "no function's name starts with" --only nothing
refused "no function's name starts with" --unproved-module impl
refused "note.txt has changed"
refused "omega" "${proofs[@]}" --only f
refused "out of date"
refused "out of date"
refused "out of date"
refused "out of date"
refused "support this recursive type"
refused 'pub f. in proofs.* export it' --antt "Lib.antt=$work/Root.antt" --antt "Hidden.antt=$work/Below.antt"
refused 'take no .mod. line' --antt "Lib.antt=$work/Root.antt" --antt "Invariants.antt=$work/Below.antt"
refused() {
refused_with_tests "a test is a plain function" '#[test] fn assumes() requires { ⊥ } {}'
refused_with_tests "always io { ⊤ }. to allow" "$first #[test] fn plain() { first() }"
refused_with_tests "from an ordinary function" "$first trait Run { fn run(); } #[cfg(test)] impl Run for u8 { fn run() { first() } }"
refused_with_tests "goal first-requires" "$first #[test] fn late() always io { ⊤ } { first() }"
refused_with_tests "goal overflow_add" '#[cfg(test)] fn next(n: u8) -> u8 { n + 1 }'
refused_with_tests "goal returns" '#[test] fn claims() ensures { ⊥ } {}'
refused_with_tests "raw pointer" '#[test] fn dangles() { let p = { let x = 1u8; &raw const x }; let _y = unsafe { *p }; }'
refused_with_tests() {
refuses contracts "axiom.*anything" --antt "Lib.antt=$work/Specs.antt" "$work/main.rt"
refuses contracts "logic is out of date" --checked-logic "$work/logic" "$work/main.rt"
refuses contracts "logic is out of date" --checked-logic "$work/logic" "$work/main.rt"
refuses link "object was built with" --unproved "$work/object" --max-type-depth 9
refuses logic "doesn't take" --checked-logic "$work/logic"
refuses logic "is given twice"
refuses logic "made from other files"
refuses logic "needs more of the logic"
refuses logic "was made from other files"
refuses logic "was made from other files"
refuses logic 'no .mod. line'
refuses theorem "wasn't made in this logic" --contracts "$work/contracts" "$work/main.rt"
refuses theorem "wasn't made in this logic" --contracts "$work/contracts" "$work/main.rt"
refuses theorem "wasn't made in this logic" --contracts "$work/contracts" "$work/main.rt"
refuses typing "COUNT.*type and first value" "$work/theorem"
refuses typing "theorem is out of date, since .*Specs.antt" --contracts "$work/lib.contracts" "$work/theorem"
refuses typing "type check with .*depth 1" "$work/theorem" --max-type-depth 1
refuses typing "wasn't made in this logic" "$work/theorem"
refuses verdict "at least 9" "$work/typing" --max-type-depth 8
refuses verdict "declares another logic.*Extra"
refuses verdict "doesn't cover .*extra/Other.iantt"
refuses verdict "getpid.*which is foreign" "$work/theorem"
refuses verdict "is given twice"
refuses verdict "needs more of the logic"
refuses verdict "out of date, since .*Specs.antt" "$work/theorem"
refuses verdict "type check with .*depth 1" "$work/theorem" --max-type-depth 1
refuses verdict "wasn't made in this logic" "$work/typing"
refuses verdict "wrong kind of file" "$work/link"
refuses() {
rm "$work/extra/Other.iantt"
rm -r "$work/logic"
rm -r "$work/logic"
rm -rf "$work/logic"
rm -rf "$work/logic"
rules='macro_rules! m { ($n:literal) => { fn main() -> u8 ensures { result ≡ $n } { 7 } }; }'
run contracts "$work/main.rs"
run logic
run logic
run logic
run logic
run theorem --contracts "$work/contracts" "$work/main.rs"
run typing "$work/theorem"
run typing "$work/theorem"
run typing "$work/theorem"
run typing "$work/theorem"
run verdict "$work/theorem"
run verdict "$work/theorem"
run verdict "$work/theorem"
run verdict "$work/typing"
run verdict "$work/typing" --max-type-depth 9
run() {
same_in_one_step() {
sed -i 's/by_entry,//' "$work/RattleChecker/Terms.antt"
sed -i 's/pos 0/pos 1/' "$work/Invariants.antt"
sed -i 's/pos 1/pos 0/' "$work/Invariants.antt"
shape='enum Shape { Oblong { width: u8, height: u8 } } fn main() {}'
shapes='pub mod flat { pub trait Shape { ghost sides: { ℕ } = { 3 }; } }
sides='ensures { result-Shape.sides ≡ 3 } { 0u8 }'
source "$(dirname "$0")/steps.sh"
specs=(--antt "Lib.antt=$work/Specs.antt" --antt "Sizes.antt=$work/Sizes.antt")
static BIG: Digit = digit(30);
status = 7
step contracts
step contracts
step contracts
step contracts
step contracts
step contracts
step contracts
step contracts
step contracts
step contracts
step contracts
step contracts
step contracts
step contracts
step contracts
step contracts
step contracts
step contracts
step contracts
step contracts
step contracts
step contracts
step contracts
step contracts
step contracts "${below[@]}"
step contracts "${specs[@]}"
step contracts "${specs[@]}"
step contracts --antt "ForTests.antt=$work/ForTests.antt" --tests
step contracts --antt "Lib.antt=$work/Specs.antt"
step contracts --checked-logic "$work/logic"
step contracts --checked-logic "$work/logic"
step contracts --checked-logic "$work/logic"
step contracts --checked-logic "$work/logic"
step expand
step expand
step theorem "${below[@]}" --contracts "$work/contracts"
step theorem "${files[@]}"
step theorem --contracts "$work/contracts"
step theorem --contracts "$work/contracts"
step theorem --contracts "$work/contracts"
step theorem --contracts "$work/contracts"
step theorem --contracts "$work/contracts"
step theorem --contracts "$work/contracts" "${proofs[@]}" --only f
step theorem --contracts "$work/contracts" --antt "Invariants.antt=$work/Invariants.antt"
step theorem --contracts "$work/contracts" --antt "Invariants.antt=$work/Invariants.antt"
step theorem --contracts "$work/contracts" --antt "Invariants.antt=$work/Invariants.antt" --only f
step theorem --contracts "$work/contracts" --antt "Lib.antt=$work/Proofs.antt"
step theorem --contracts "$work/contracts" --max-type-depth 1
step theorem --contracts "$work/contracts" --max-type-depth 1
step theorem --contracts "$work/contracts" --max-type-depth 9
step theorem --contracts "$work/contracts" --unproved-module calls
step theorem --contracts "$work/contracts" --unproved-module rest
step theorem --spec "Lib.antt=$work/Specs.antt" 2> "$work/errors" || true
step() {
struct D<'a>(&'a u8, u8); impl D<'_> { fn clear(&mut self) { self.1 = 0; } }
struct Grows<T>(Holder<Next<T>>); struct Next<T>(T);
struct Inner(u8); impl Drop for Inner { fn drop(&mut self) {} }
struct Own<T>(T); impl Copy for Own<u8> {} impl Copy for Own<u16> {}
struct Start(Grows<u8>); fn main() -> u8 { 7 }' > "$work/main.rt"
T = Unit {0}' > "$work/$it/Lib.antt"
told "$closures"'
told "$closures"'
told "$digit
told "$hiding const OLD: u8 = 2; const NEW: u8 = 2; fn f() ensures { $same → ⊥ } { trace!(); }" "both a variant and a constant"
told "$hiding const VERSION: u8 = 2; fn f() -> u8 ensures { types.VERSION ≡ 2 → result ≡ 1 } { trace!(); 0 }" "both a variant and a constant"
told "$hiding mod m { pub static OLD: u8 = 2; pub static NEW: u8 = 2; } use m::*; fn f() ensures { $same → ⊥ } { trace!(); }" "both a variant and a constant"
told "$shapes pub fn f() -> impl flat::Shape + deep::Shape + Solid $sides" "could mean several bounds"
told "$shapes pub fn f() -> impl flat::Shape + Solid $sides" "could mean several bounds"
told "$shapes use deep::Shape; use flat::Shape as Plane; pub fn f() -> impl Plane + Solid + Shape $sides" "could mean several bounds"
told "fn f(n: u8) -> u8 { 'step: { if n == 0 { return 1; } } n }" \
told "fn f(n: u8) -> u8 { let mut m = 0; 'step: { m = n; } m }" \
told "fn f(n: u8) -> u8 { let mut m = 0; 'step: { match n { 1 => m = 2, 2 => m = 1, _ => {} } } m }" \
told "fn f<'a>(get: fn() -> &'static u8) -> fn() -> &'a u8 { get }" "$varies"
told "fn g<'a>(_: fn() -> &'a u8, _: &'a u8) {} fn f(get: fn() -> &'static u8) { let a = 1; g(get, &a) }" "$varies"
told "pub $digit pub const BIG: Digit = digit(30);" "invariants of its values" "pub BIG-constant-value-invariants"
told "trait Pick { fn pick(a: &u8, b: &u8); }
told '#[thread_local] static N: u8; fn f() -> u8 { unsafe { N } }' \
told '#[thread_local] static N: u8;' "a thread local needs a description" "main.rt:1:1"
told '#[total] fn f(a: u8) { if a > 0 { f(a - 1) } }
told '#[total] fn f(again: bool) { if again { g() } } #[total] fn g() { f(false) }' \
told 'fn f() {
told 'fn f() {} fn g(a: u8) -> u8 { let half = a / 2 + 1; half + a }' "goal overflow_add-result"
told 'fn f(a: u8) -> (u8, u8) { (a, a) }' "its proof needs .core."
told 'fn f(a: u8) -> u8 ensures { a < result } { if a == 0 { return 1; }
told 'fn f(a: u8) -> u8 { a / 2 + 1 }' "has goals that proofs/" "found 1 error"
told 'fn f(a: u8) -> u8 { let half = a / 2 + 1; half + a }' \
told 'fn f(mut n: u8) -> u8 ensures { result < 9 } { while n > 9 { n = n / 2; } n }' \
told 'fn f(mut n: u8) -> u8 { while n > 9 { n = n / 2; } n }' "in a universe above the logic's level"
told 'fn f(n: usize) -> *const u16 { n as *const u16 }' \
told 'fn f(p: *const u8) -> u8 { unsafe { *p } }' \
told 'fn f(x: u8) spec { λ run. terminates run } {}' "this spec has more than triples" "f-spec-by_hand"
told 'fn h<level l, level m>() where l >= { m + 1 }, logic l {} fn g() { h() }' \
told 'fn h<level m, level n>() where n >= { m + 1 } {} fn g<level k>() { h::<k, 0>() }' \
told 'fn main() -> u8 ensures { result ≡ 3 } { 7 }' "rests on the axiom"
told 'macro_rules! hidden { () => { a } }
told 'macro_rules! hidden { () => { b } } pub fn f(hidden!(): u8) requires { b ≡ 1 } {}' "each parameter must be a name"
told 'macro_rules! hidden { () => { let b = 1u8; } }
told 'macro_rules! twice { ($x:expr) => {{ let a = $x; a + a }} }
told 'mod m { #![dialect(Rust)] #[macro_export] macro_rules! next { ($a:expr) => { $a + 1 } } }
told 'mod m { fn f(a: u8) -> u8 { a / 2 + 1 } } fn g(a: u8) -> u8 { a / 2 + 1 }' \
told 'pub const HALF: f64 = 0.5; fn f() ensures { types.HALF ≡ types.HALF } {}' 'lacks .HALF., since'
told 'static N: u8 = 1; const A: [u8; 1] = [unsafe { *(&N as *const u8) }];
told 'struct S(fn(u8)); fn f(p: fn(u8)) -> S { S(p) }' \
told 'struct S<T>(pin T); fn g<T>(_: &pin mut T) {} fn f<T>(s: &pin mut S<S<T>>) { g(&pin mut s.0.0) }' \
told 'struct Twins<T> { one: T, other: T, n: u8, ghost same: { one ≡ other } }
told 'trait T { fn a(&self); fn b(&self) { self.a() } } impl T for u8 { #[unconfined] fn a(&self) {} }
told 'trait T { fn a(&self); } impl T for u8 { #[unconfined] fn a(&self) {} } fn keep<X: T>(_: &X) {}
told 'trait T { fn go(&self, f: fn(u8) -> u8); }
told 'trait T<level m> { fn f(&self); } fn low<X: T<0>>(x: &X) {}
told() {
told_early "$hiding static VERSION: u8 = 2; struct S { n: u8, ghost one: { types.VERSION ≡ 2 → n ≡ 1 } } fn f() { trace!(); }" "both a variant and a constant"
told_early 'const A: u8 = 255 + 1;' "computing this constant faulted"
told_early 'const A: u8 = { prove! { ⊥ }; 1 };' "can't have a .prove!"
told_early 'fn f() {}' "this hole needs" 'P : Type 0\nP = ?\n'
told_early 'fn main() -> u8
told_early 'fn main() -> u8 ensures { (P : ℕ → Type 0) → P 7 → P result } { 7 }' "where l >= 1, logic l"
told_early 'pub fn f() ensures { specs.P } {}' "the numeral" 'pub P : Type 0\nP = 3\n'
told_early 'pub fn f(a: u8) requires { a ≡ true } {} fn g() { f(1) }' "is not a constructor"
told_early 'pub unsafe trait Pool { ghost id: { ℕ }; }' "each ghost member of an .unsafe trait."
told_early() {
touch "$work/added/Lib.antt"
touch "$work/extra/Lib.antt" "$work/extra/Sub/Lib.antt"
touch "$work/extra/Other.iantt"
tracking=()
tracking=(--untracked)
unnamed impl-T-for-S-f-block-1-K 'trait T { fn f() -> u8; } struct S;
unnamed impl-T-for-S-K 'trait T { const K: u8 = 1; } struct S; impl T for &S { const K: u8 = 2; } impl T for S {}'
unnamed impl-W-1-K 'struct W<const N: i8>; impl W<-1> { const K: u8 = 2; } impl W<1> { const K: u8 = 1; }'
unnamed() {
unsafe impl Owns for Outer {
unsafe impl<#[may_dangle] 'a> Drop for D<'a> { fn drop(&mut self) { $used; } }" \
unsafe impl<T> Owns for Own<T> {
unset 'logic[-1]' && unset 'logic[-1]'
use_real_logic
use_real_logic
use_real_logic
use_real_logic
use_real_logic() {
varies="a lifetime that varies inside a function's type"
{ cat "$LOGIC_HASHES"; bash "$hash_library" Extra "$work/extra" Lib.antt Other.iantt Sub/Lib.antt; } > "$hashes"
{ cat "$LOGIC_HASHES"; bash "$hash_library" Extra "$work/extra" Lib.antt Sub/Lib.antt; } > "$hashes"
{ cat "$LOGIC_HASHES"; bash "$hash_library" Extra "$work/extra" Lib.antt zero Sub/Lib.antt; } > "$hashes"
{ cat "$LOGIC_HASHES"; tail -n 1 "$LOGIC_HASHES"; } > "$hashes"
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
}
}
}
}
}
}
}
}
}
}' > "$work/main.rt"
}' > "$work/main.rt"
}' \
}' \
◌⋀◌ it _ = record it { ensures = λ _ _. Unit {0} }' > "$work/Specs.antt"
