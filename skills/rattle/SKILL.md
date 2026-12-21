---
name: rattle
description: Write, prove and speed up Rattle programs (.rt files, with specs/ and proofs/ in AnTT). Use for contracts, loop invariants, open goals, proof errors and fast code under a fixed spec.
license: Apache-2.0
---

# Writing and proving Rattle

Rattle looks like Rust, but contracts and proofs are written in AnTT, a proof assistant like Agda. Paths here start at the root of Rattle's repository, which holds `rattle/` and `antt/`. From another Bazel module, the `local_path_override` in `MODULE.bazel` names the `rattle/` folder.

Read `rattle/docs/GUIDE.md` once (5,000 tokens). This page adds what the guide leaves you to find out. For AnTT's syntax and tactics, use the `antt` skill. Search the long documents by heading, and don't read them whole.

## The loop

1. Write the spec, the code and its contracts. Put the default tactic's line in `proofs/Lib.antt`.
2. From your Bazel module's root, run `bazel run //PACKAGE:NAME.dev`, adding `-- --only PREFIX` for some functions. A small crate takes seconds, so run it after each edit.
3. The output names each open goal, the facts that it may use, and the text to paste. Never guess a name: copy it. For long output, first filter with `grep -E '^error|^    goal'`.
4. Give every loop its invariant first. Then see what the tactic leaves.
5. For each goal that is left, ask whether it is true from the printed facts. If not, strengthen an invariant or a callee's `ensures`, since a caller never sees a body. If so, add a lemma to the tactic's rule set, or answer that one goal.
6. You are done when `bazel build` exits with 0. `.dev` gives no verdict, and leaves tests to `NAME.tests.dev`.

Open goals are normal, and most proofs come to a few short lemmas by induction. A missing library lemma is no dead end: state it and prove it. Close goals one at a time, and expect twenty runs or more. Under a time limit, read the clock with `date` instead of guessing, and use the time that is left.

Never get a pass by weakening a contract, strengthening a `requires`, or adding `proved = False`, `unproved` or `axioms`, unless you were asked to. If a claim can't be proved, say which goal is open and why.

## A whole crate

`BUILD.bazel`. `Vec` and `Box` come with `std`.

```
load("@rattle//bazel:rules.bzl", "rattle_library")

rattle_library(name = "sift", deps = ["@rattle//library/std"])
```

`src/lib.rt`. Without the first line, each goal also has to hold for a 32-bit `usize`.

```rattle
#![targets("x86_64-linux")]

ghost { from native.List use get_elem? as item_at };

#[total]
pub fn small(items: &[u32], limit: u32) -> Vec<u32>
    ensures { result ≡ specs.below limit items.now }
{
    let mut kept = Vec::new();
    for &x in items {
        if x < limit {
            kept.push(x);
        }
    }
    kept
}

#[total]
pub fn find(items: &[u32], key: u32) -> Option<usize>
    ensures hit { (i : ℕ) → result ≡ Some i → item_at items.now i ≡ Some key }
    ensures miss { result ≡ None → (i : ℕ) → item_at items.now i ≢ Some key }
{
    let mut i = 0;
    while i < items.len() {
        if items[i] == key {
            return Some(i);
        }
        i += 1;
    }
    None
}
```

An AnTT file imports nothing by itself, not even `ℕ`, `≡` or `<`. Missing imports are the most common error and unused ones are harmless, so paste this whole block into each file below, above all definitions. Drop or rename (`as`) a name that clashes with yours. `×`, `→`, `⊥`, `¬`, `tt` and `absurd` are built in.

```antt
from Prim.Native.Nat use suc, zero
from RattleGenerated.Prelude use
    Bool, Err, List, None, Ok, Option, Result, Some, [], bit_and, bit_or, bit_xor, cond, drop, eqb, false,
    inl, inr, leb, length, ltb, max, min, not, pos, refl, take, true, ℕ, ℤ, ⊤, ◌%◌, ◌&&◌, ◌*◌, ◌*ℤ◌, ◌++◌,
    ◌+◌, ◌+ℤ◌, ◌-◌, ◌-ℤ◌, ◌/◌, ◌<◌, ◌<ℤ◌, ◌>◌, ◌^◌, ◌||◌, ◌↔◌, ◌∷◌, ◌≡◌, ◌≢◌, ◌≤◌, ◌≤ℤ◌, ◌≥◌, ◌⊎◌
from Rattle.core.specs.Lemmas.Unsafe.Elements use
    at_back, at_bound, at_front, at_set, at_set_other, at_set_same, at_take, drop_next, has_some,
    swap_permutes, take_next
from native.List use
    elements, get_elem?, get_elem?-eq-get_or, get_elem?-eq-none, get_or, lengths, replicate, set
from std.List use Perm, append-nil, append_assoc, map, reverse
use std.List.Perm
from std.Path use ap, subst, sym, ◌∙◌
```

`specs/Lib.antt`. Write `abbrev pub`, also for recursive definitions, so that clauses can name it and tactics see inside. A predicate's type ends in `Type 0`.

```antt
-- the imports above

abbrev pub below : ℕ → List ℕ → List ℕ
below _ [] = []
below limit (x ∷ rest) = cond (ltb x limit) [ x ] [] ++ below limit rest
```

`proofs/Invariants.antt`

```antt
from RattleGenerated.Prelude use ThisTarget
mod invariants ⦃this_target : ThisTarget⦄ where

from Rattle.sift.crate.given use find-given, small-given
from Rattle.sift.specs use below
-- the imports above

abbrev pub small {𝓁} : small-given {𝓁, _}
small = record {
  loop-x = λ now. now.kept ++ below now.limit now.x-iterator ≡ below now.limit now.items.now;
}

abbrev pub find {𝓁} : find-given {𝓁, _}
find = record {
  loop-i = λ now. (j : ℕ) → j < now.i → get_elem? now.items.now j ≢ Some now.key;
  loop-i-measure = λ now. length now.items - now.i;
}
```

`proofs/Lib.antt`

```antt
