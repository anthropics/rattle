---
name: antt
description: Write, check and fix definitions and proofs in AnTT, a cubical type theory with Agda-like syntax. Use for .antt files, antt-project.json, and AnTT errors or goals.
license: Apache-2.0
---

# AnTT

AnTT is a proof checker: dependent types, Agda-like syntax, a cubical core. A proof is a term. There are no tactic scripts: `rw`, `simp`, `omega` and `grind` are terms that stand where a proof is expected. Lean and Agda habits give wrong text often, so read the tables below before writing. Paths here are relative to the AnTT folder, written `ANTT`. Build the checker there with `cargo build --release -p antt`.

## Project and loop

`antt-project.json`, beside a folder `src/` whose root module is `src/Lib.antt`:

```json
{"name": "demo", "mounts": {"std": "ANTT/lib", "native": "ANTT/lib/native"}, "native-extensions": ["nat"]}
```

A file is a module only if its parent names it: `pub mod Foo` in `src/Lib.antt` makes `src/Foo.antt` the module `demo.Foo`. A sibling is imported through the library's name, `from demo.Foo use f`, and sees only what is `pub`. `omega` and `grind` need the extension `nat`.

```
antt check --allow-holes src/Foo.antt   # while working: goals and errors of one file
antt check src                          # to finish: exit 0 means no hole and no error
antt info src/Foo.antt:12:7             # goal of a hole, type of a name, where it is defined
antt type src/Foo.antt NAME             # also an imported name or a path: std.List.map
antt nf src/Foo.antt NAME               # evaluate a definition
antt fmt src/Foo.antt                   # format, sort imports
```

1. Write the signature and `f x y = ?goal`, with the binders on the left. Check, and read the context and the line after `⊢`.
2. Fill in from the outside, leaving named holes. `{! e !}` tries `e` at a goal; `rw e ?` and `simp L ?` show what is left.
3. Read the first sentence of a refusal: it mostly says what to write, such as a `use` line, an `unfolding` line or a missing clause.
4. Finish with `antt check src`. A check of `src/Lib.antt` skips the children that it does not import.

Exit status: 0 accepted, 1 refused, 2 wrong call, 3 a limit was met. A `Parse` or `Layout` error voids the whole file and hides every other error, so fix it first. The cache is trusted; for a verdict on someone else's text, add `--no-cache` and read `antt print --standalone FILE THEOREM`.

In a Rattle crate there is no project file: `bazel run //PACKAGE:NAME.dev` stands for `antt check --allow-holes`, and the step limit can't be raised. The `rattle` skill has the rest.

## A worked file

```antt
from Prim.Native.Nat use suc, zero, ℕ, ◌+◌, ◌<◌, ◌≤◌
from native.Bool use leb
from native.Nat use add_assoc, zero-add
from std.Bool use Bool, cond, false, true
from std.List use List, [], ◌++◌, ◌∷◌
from std.Logic use inl, inr, ◌⊎◌
from std.Path use ap, refl, sym, ◌∙◌, ◌≡◌

data Tree {ℓ} (A : Type ℓ) : Type ℓ where
  leaf : Tree A
  node : Tree A → A → Tree A → Tree A

-- A function by clauses. Levels stand after the name, in the signature only.
size {ℓ} : {A : Type ℓ} → Tree A → ℕ
size leaf = 0
size (node l x r) = suc (size l + size r)

mirror {ℓ} : {A : Type ℓ} → Tree A → Tree A
mirror leaf = leaf
mirror (node l x r) = node (mirror r) x (mirror l)

-- Induction is recursion. `unfolding` opens definitions, also those of this file.
mirror-mirror {ℓ} : {A : Type ℓ} (t : Tree A) → mirror (mirror t) ≡ t
unfolding mirror
mirror-mirror leaf = refl
mirror-mirror (node l x r) = rw (mirror-mirror l, mirror-mirror r) refl

-- No tactic does induction: list the recursive calls as facts.
size-mirror {ℓ} : {A : Type ℓ} (t : Tree A) → size (mirror t) ≡ size t
unfolding size mirror
size-mirror leaf = refl
size-mirror (node l x r) = omega (size-mirror l, size-mirror r)

-- `elim` is the match expression. `(r → ih)` names the induction hypothesis.
sum : List ℕ → ℕ
sum = elim [ [] ↦ 0 | x ∷ (r → ih) ↦ x + ih ]

sum-append : (xs ys : List ℕ) → sum (xs ++ ys) ≡ sum xs + sum ys
unfolding sum
sum-append [] ys = sym (zero-add (sum ys))
sum-append (x ∷ xs) ys = simp (sum-append xs ys, add_assoc)

record Span : Type 0 where
  lo : ℕ
  hi : ℕ
  ordered : lo ≤ hi

widen : Span → Span
widen s = record s { hi = s.hi + 1; ordered = omega s.ordered }

-- Σ is `×` with a binder. It is flat: the fields are .0 .1 .2
between : (a b : ℕ) → a + 2 ≤ b → (m : ℕ) × (a < m) × (m < b)
between a b h = (a + 1, omega, omega)

-- `grind` joins arithmetic, equations and case splits.
larger : ℕ → ℕ → ℕ
larger a b = cond (leb a b) b a

larger_is : (a b : ℕ) → (a ≤ larger a b) × (b ≤ larger a b)
unfolding larger
larger_is a b = grind

-- To split on a computed value and keep the equation, pass it and `refl` to a helper.
zero_or_suc : (f : ℕ → ℕ) (n : ℕ) → (f n ≡ 0) ⊎ ((m : ℕ) × (f n ≡ suc m))
zero_or_suc f n = go (f n) refl
  where
    go : (k : ℕ) → f n ≡ k → (f n ≡ 0) ⊎ ((m : ℕ) × (f n ≡ suc m))
    go zero e = inl e
    go (suc m) e = inr (m, e)

-- A hole shows its goal, here what `rw` left.
todo : (a b : ℕ) → a ≡ b → a + a ≡ b + b
todo a b p = rw p ?rest
```

## Definitions are shut

A definition does not compute for its users, not even in its own file. `twice 2 ≡ 4` by `refl` is refused until the line `unfolding twice` stands under the signature, at the signature's column. Tactics obey it too: to `omega` and `grind` a shut call is an unknown, and `simp f` opens nothing.

- `unfolding f g` opens them in the body, never in the signature. `unfold f in e` opens them for one term, also in a signature.
- `abbrev f : …` unfolds everywhere. Use it for what a type must compute with, such as a function into `Type 0`, and for instances.
- Outside its module and those below it, `f` can be opened only if it is `unfoldable pub` or `abbrev pub`. Otherwise use its lemmas.
- A goal says what a stuck call waits for. Split on that variable.
- Open little. A shut call is compared by its arguments, which is cheap and lets `_` be solved.

## Two kinds of ℕ

| | native, `Prim.Native.Nat` | unary, `std.Nat` |
