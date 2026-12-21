


















































            kept.push(x);
            return Some(i);
        i += 1;
        if items[i] == key {
        if x < limit {
        }
        }
    at_back, at_bound, at_front, at_set, at_set_other, at_set_same, at_take, drop_next, has_some,
    Bool, Err, List, None, Ok, Option, Result, Some, [], bit_and, bit_or, bit_xor, cond, drop, eqb, false,
    elements, get_elem?, get_elem?-eq-get_or, get_elem?-eq-none, get_or, lengths, replicate, set
    ensures hit { (i : ℕ) → result ≡ Some i → item_at items.now i ≡ Some key }
    ensures miss { result ≡ None → (i : ℕ) → item_at items.now i ≢ Some key }
    ensures { result ≡ specs.below limit items.now }
    for &x in items {
    inl, inr, leb, length, ltb, max, min, not, pos, refl, take, true, ℕ, ℤ, ⊤, ◌%◌, ◌&&◌, ◌*◌, ◌*ℤ◌, ◌++◌,
    kept
    let mut i = 0;
    let mut kept = Vec::new();
    None
    swap_permutes, take_next
    while i < items.len() {
    }
    }
    ◌+◌, ◌+ℤ◌, ◌-◌, ◌-ℤ◌, ◌/◌, ◌<◌, ◌<ℤ◌, ◌>◌, ◌^◌, ◌||◌, ◌↔◌, ◌∷◌, ◌≡◌, ◌≢◌, ◌≤◌, ◌≤ℤ◌, ◌≥◌, ◌⊎◌
  loop-i = λ now. (j : ℕ) → j < now.i → get_elem? now.items.now j ≢ Some now.key;
  loop-i-measure = λ now. length now.items - now.i;
  loop-x = λ now. now.kept ++ below now.limit now.x-iterator ≡ below now.limit now.items.now;
# Writing and proving Rattle
#![targets("x86_64-linux")]
## A whole crate
## Answering goals
## How clauses see values
## Invariants
## Rust habits that fail
## The loop
## What to copy
## Where to read more
#[total]
#[total]
- `+`, `[i]`, `as` and float operators are goals, and nothing checks them at run time.
- `println!` needs `#[unconfined]`, and then `main` can promise nothing. Put the contract on a function that it calls, or copy `cat` below.
- `suc i` and `i + 1` aren't equal by `refl`. `grind` joins them, and so does `let next : i + 1 ≡ suc i = omega in ap (λ n. take n xs) next ∙ ..`.
- A `&` variable is `now.xs.now` in an invariant, but `now.xs` in a measure. For a `&mut`, `now.v.old` is its current value, `now.args.v.old` its value on entry to the function, and a measure sees `now.v`.
- A `pub` lemma with a function's name counts as its answer, so name lemmas apart.
- A generic function takes its generics first: `abbrev pub f {𝓁} : (g : _) → f-given {𝓁, _} g`.
- A loop is named after its `for` variable, or the first variable in its condition. A label names it instead: `'scan: while` gives the field `scan`.
- A loop keeps only what its invariant says. Include bounds such as `now.low ≤ now.high`, lengths that stay the same, and a changed struct's own invariant.
- A name in a clause's pattern binds a variable, so `Some LIMIT ↦ ..` matches anything. Write `result ≡ Some types.LIMIT`.
- A struct, an enum, a type parameter, a closure parameter or a `dyn` can't go out of scope unless it is `Drop` or `Copy`. Write `#[derive(Drop)]`, `T: Drop`, `impl Fn(u8) + Drop` and `Box<dyn S + Drop>`.
- A total recursive `f` needs `abbrev pub f-size` here. To drop a recursive type in total code, mark it `#[derive(Drop)] #[total]` and give `T-impl-Drop-drop-size`. Copy `rattle/tests/programs/separate/c`.
- After an `if` or a `match` joins, split on it: `elim known.if-x-y.branch [ inl way ↦ .. | inr way ↦ .. ]`, or `known.match-e.branch`. An arm's own facts are `way.STEP.FIELD`. Indent the arms if they take several lines.
- An impl can't add clauses. Put them on the trait, over a `ghost` member.
- Answer only what the tactic leaves, one `f-GOAL` at a time. A record for `f-needs` has to fill every field.
- Facts are `known.STEP.FIELD`, as printed: `known.requires` (with several clauses, `.NAME` or `.unnamed-2`), `known.loop-i.invariant`, `known.push.ensures.value` (or the clause's name), `known.element-xs.is`, `known.i.is`.
- If `grind_qf` or `omega` prints values that break the goal, read them (`grind_qf` prints none under `only`). Real values mean a bug or a weak invariant, and impossible ones mean that a fact is missing.
- If `grind` stops at its own limit, that says nothing of the goal. Cut it into typed steps, each with just its facts: `let step : a ≡ b = grind_qf only (known.push.ensures.value) in grind only (step, ..)`. Give lemmas and quantified facts their arguments yourself.
- If `self`'s type has a `Model`, its fields are `now.fields_of-self.n`. The model's `λ` names every field, in order. A method's names start with `impl-TYPE-`.
- In the output, a goal may use the facts that are printed above it. A wrong field, such as `known.zzz`, lists them all.
- In total code, a `while` or a `loop` also needs `loop-i-measure`. A `for` usually doesn't.
- Iterator chains, closures that capture `&mut`, `dyn`, `Cell` and match guards are hard to prove things about. Use `for` loops, generics, `&mut` and plain arms.
- Longer lemmas go in `proofs/NAME.antt`, with `pub mod NAME` in `proofs/Lib.antt` (not for `Invariants`). Import them `from Rattle.CRATE.crate.proofs.NAME`. Such a file needs the two header lines, with `mod NAME`, only if it cites a goal.
- Over a slice or a `Vec`, `now.x-iterator` is the list of what `for x in` has left. Such loops are the easiest to prove, with a spec that recurs on the list. Over `a..b` there are `now.i` and `now.i-end`. For loops over indices, a spec in terms of `get_or` or `take i` fits better.
- Raw pointers need a proof by hand, which is much more work. Where you can choose, use indices, `split_at_mut`, `Simd`, `std::slot` (`Slot`, and `Slots` on the heap) or the library's collections. Where you can't, label one block and give `f-LABEL` in `Invariants.antt`, since a label alone does nothing.
- State a fact that many goals need once, by `prove! { .. };` in the body.
- Tactics do no induction. Prove the fact about your spec as a lemma, by cases and a recursive call, and add it to `default_tactic`. It has to be `pub`, and above that line:
- The modules `needs`, `given`, `goals`, `contracts` and `types` are generated, and no file has their text, so don't search for it. Errors show their names: `record { zzz = tt }` lists a record's fields, and importing `f-zzz` lists names that begin alike.
- To split on numbers, let `omega` prove the cases: `let cases : (i < k) ⊎ (k ≤ i) = omega in elim cases [ inl lt ↦ .. | inr ge ↦ .. ]`.
-- the imports above
-- the imports above
-- the imports above
---
---
1. Write the spec, the code and its contracts. Put the default tactic's line in `proofs/Lib.antt`.
2. From your Bazel module's root, run `bazel run //PACKAGE:NAME.dev`, adding `-- --only PREFIX` for some functions. A small crate takes seconds, so run it after each edit.
3. The output names each open goal, the facts that it may use, and the text to paste. Never guess a name: copy it. For long output, first filter with `grep -E '^error|^    goal'`.
4. Give every loop its invariant first. Then see what the tactic leaves.
5. For each goal that is left, ask whether it is true from the printed facts. If not, strengthen an invariant or a callee's `ensures`, since a caller never sees a body. If so, add a lemma to the tactic's rule set, or answer that one goal.
6. You are done when `bazel build` exits with 0. `.dev` gives no verdict, and leaves tests to `NAME.tests.dev`.
```
```
```
```
```
```
```
```
```
```antt
```antt
```antt
```antt
```antt
```rattle
```sh
`BUILD.bazel`. `Vec` and `Box` come with `std`.
`proofs/Invariants.antt`
`proofs/Lib.antt`
`specs/Lib.antt`. Write `abbrev pub`, also for recursive definitions, so that clauses can name it and tactics see inside. A predicate's type ends in `Type 0`.
`src/lib.rt`. Without the first line, each goal also has to hold for a 32-bit `usize`.
A contract can be too weak and still prove. Cover each case of the result and the new state, then break the body on purpose and check that the build refuses it.
A library function's contract is in its source, as in `grep -Rn -A6 'fn swap' rattle/library/core/src/slice`. Many rarer methods have none yet. `Rattle.core.specs.X` is `rattle/library/core/specs/X.antt`, `native` is `antt/lib/native/src`, `std` is `antt/lib/src`, and a name like `RattleSep` is a folder of `rattle/logic`, with `RattleIeee` and `RattleIntegers` under `semantics`. Search only there, and with `grep -R` or `rg -L`, since many files are links.
abbrev pub below : ℕ → List ℕ → List ℕ
abbrev pub find {𝓁} : find-given {𝓁, _}
abbrev pub small {𝓁} : small-given {𝓁, _}
An AnTT file imports nothing by itself, not even `ℕ`, `≡` or `<`. Missing imports are the most common error and unused ones are harmless, so paste this whole block into each file below, above all definitions. Drop or rename (`as`) a name that clashes with yours. `×`, `→`, `⊥`, `¬`, `tt` and `absurd` are built in.
below _ [] = []
below limit (x ∷ rest) = cond (ltb x limit) [ x ] [] ++ below limit rest
below-append _ [] _ = refl
below-append limit (x ∷ xs) ys = grind (append_assoc, below-append limit xs ys)
description: Write, prove and speed up Rattle programs (.rt files, with specs/ and proofs/ in AnTT). Use for contracts, loop invariants, open goals, proof errors and fast code under a fixed spec.
find = record {
find-returns-clause-miss known _ i found = grind (elements, known.loop-i.invariant i)
from native.List use
from Prim.Native.Nat use suc, zero
from Rattle.core.specs.Lemmas.Auto use auto
from Rattle.core.specs.Lemmas.Unsafe.Elements use
from Rattle.sift.crate.given use find-given, small-given
from Rattle.sift.crate.needs use find-returns-clause-miss-goal
from Rattle.sift.specs use below
from RattleGenerated.Prelude use
from RattleGenerated.Prelude use ThisTarget
from RattleGenerated.Prelude use ThisTarget
from std.List use Perm, append-nil, append_assoc, map, reverse
from std.Path use ap, subst, sym, ◌∙◌
ghost { from native.List use get_elem? as item_at };
grep -RnE -A2 '^ *((abbrev|unfoldable) )?pub [^ ]*WORD' antt/lib/native/src antt/lib/src/List* rattle/library/*/specs rattle/logic/{floats,sep}/src/Proofs
license: Apache-2.0
load("@rattle//bazel:rules.bzl", "rattle_library")
Look for a lemma before you prove one. [references/lemmas.md](references/lemmas.md) lists those on lists, bits and floats, and this finds others:
mod invariants ⦃this_target : ThisTarget⦄ where
mod proofs ⦃this_target : ThisTarget⦄ where
name: rattle
Never get a pass by weakening a contract, strengthening a `requires`, or adding `proved = False`, `unproved` or `axioms`, unless you were asked to. If a claim can't be proved, say which goal is open and why.
Open goals are normal, and most proofs come to a few short lemmas by induction. A missing library lemma is no dead end: state it and prove it. Close goals one at a time, and expect twenty runs or more. Under a time limit, read the clock with `date` instead of guessing, and use the time that is left.
pub below-append : (limit : ℕ) (xs ys : List ℕ) → below limit (xs ++ ys) ≡ below limit xs ++ below limit ys
pub find-returns-clause-miss {𝓁} : find-returns-clause-miss-goal {𝓁}
pub fn find(items: &[u32], key: u32) -> Option<usize>
pub fn small(items: &[u32], limit: u32) -> Vec<u32>
pub ruleset default_tactic = (auto, append-nil, append_assoc)
Rattle looks like Rust, but contracts and proofs are written in AnTT, a proof assistant like Agda. Paths here start at the root of Rattle's repository, which holds `rattle/` and `antt/`. From another Bazel module, the `local_path_override` in `MODULE.bazel` names the `rattle/` folder.
rattle_library(name = "sift", deps = ["@rattle//library/std"])
Read `rattle/docs/GUIDE.md` once (5,000 tokens). This page adds what the guide leaves you to find out. For AnTT's syntax and tactics, use the `antt` skill. Search the long documents by heading, and don't read them whole.
small = record {
The guide's `pub from .. use auto as default_tactic` is the same as a rule set of just `auto`. A clause in `.rt` sees only the names of `RattleGenerated.Prelude`, `specs.NAME`, `types.NAME` and what a `ghost { from .. use .. };` brings.
use std.List.Perm
{
{
| "no proof can be generated yet" | `rattle/compiler/proving/proof-terms/README.md`: What is unsupported |
| `&str`, `String`, `char` | The list of its bytes, and `ℕ` |
| `(A, B)`, `P × Q × R` | Flat, with `.0`, `.1` and `.2` |
| `1 << k` | `with_powers` | The same |
| `a & b`, `x << k`, `x >> k`, `!x` on `u32` | `bit_and a b`, `x * 2 ^ k % 2 ^ 32`, `x / 2 ^ k`, `2 ^ 32 - 1 - x` |
| `bool` | `Bool`, which isn't a proposition: write `b ≡ true` or `result ≡ ltb a 3` |
| `Box<T>` | Just `T` |
| `enum E` or a constant `K` | `types.Variant`, `types.K`. Specs import `from Rattle.CRATE.types use E, Variant`, and `m-E` if it is in module `m`. |
| `f(a, b)`, `xs.len()` | `f a b`, `length xs.now`. Put spaces around every operator. |
| `f64` | `Float`, which the default tactic doesn't know |
| `get_elem?` of those, loops over indices, swaps | `at_front`, `at_back`, `at_take`, `at_set_same`, `at_set_other`, `take_next`, `drop_next`, `swap_permutes` | The imports above |
| `get_or` of `++`, `take`, `drop`, `set` | `elements`, `lengths` | `native.List` |
| `get_or`, push and pop, `==` on slices | `with_elements`, `with_lists` | `Rattle.core.specs.Lemmas.Auto` |
| `i32` | `ℤ`: `x <ℤ pos 100`, `x +ℤ pos 1` |
| `u8` to `u64`, `usize` | `ℕ`, where `-` stops at 0 |
| `Vec<T>`, `[T; N]` | `List T`. `xs[i]` gives `get_elem? xs i ≡ Some v`, and a write gives `set xs i v`. On a `Vec`, these go through the step `deref` or `deref_mut`, whose `ensures` says that the slice is the same list. |
| `x: &mut T` | `x.old` and `x.new` |
| `x: &T` | `x.now` |
| A large program, or fast code under a simple spec | [references/large.md](references/large.md), before you write code |
| A message that you don't understand | [references/errors.md](references/errors.md) |
| A type with an invariant and a model | `rattle/tests/programs/set`, `rattle/tests/programs/by_hand/slots` |
| Claims about standard input and output | `rattle/tests/programs/cat`, and `cp` or `save` beside it for files |
| Code | In a clause or spec |
| Each clause, traits, hidden parts, levels | `rattle/docs/REFERENCE.md`, then `rattle/compiler/proving/statements/README.md` |
| Existing Rust code | `rattle/tests/dialect/README.md` |
| Floats | `rattle/tests/programs/quadratic/roots`, and Floats in [references/lemmas.md](references/lemmas.md) |
| For | Add to the rule set, or to a call of `grind` | From |
| For | Read |
| Hash maps | `with_maps` | `Rattle.std.specs.Lemmas.Lookups` |
| How goals and facts are named | `rattle/compiler/proving/derivation/README.md`: Goals, Answers, What a goal knows |
| Iterator adapters and `collect` | `with_iterators` | `Rattle.alloc.specs.Lemmas.Collecting` |
| One bit of a word (`test_bit`), masks | `digit_laws`, `bit_laws` | `native.Bits` |
| Raw pointers | `rattle/docs/BY_HAND.md`, then the nearest folder of `rattle/tests/programs/by_hand`. For writes through a `&mut [T]`, `rattle/library/core/proofs/Sequences/Sort/Swapping.antt`. |
| Recursive enums, parsers, compilers | `rattle/examples/exprc`, `rattle/tests/programs/set` |
| Searching and sorting in place | `rattle/library/core/src/slice` and `rattle/library/core/proofs/Sequences` |
| Signed division | `signed` | `Rattle.core.specs.Lemmas.Numbers.Integers.Signed` |
| SIMD lanes | `lanes` | `Rattle.core.specs.Lemmas.Numbers.Simd` |
| SIMD | `rattle/tests/prover/vectors`, `rattle/tests/library/simd` |
| Task | Start from |
| Threads and locks | `rattle/tests/programs/counter`, `rattle/tests/programs/forks` |
| Trait laws | `rattle/tests/programs/orders`, `rattle/tests/dialect/earliest` |
| What a verdict claims, and contracts that mislead | `rattle/docs/THREAT_MODEL.md`, `rattle/docs/THREAT_MODEL_DETAILS.md` |
|---|---|
|---|---|
|---|---|
|---|---|---|
}
}
}
}
