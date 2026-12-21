# AnTT

Research preview. Not maintained and not accepting contributions.

Copyright 2026 Anthropic PBC

AnTT[^1] is a proof assistant implementing predicative [Cartesian cubical type theory](https://www.cambridge.org/core/journals/mathematical-structures-in-computer-science/article/syntax-and-models-of-cartesian-cubical-type-theory/01B9E98DF997F0861E4BA13A34B72A7D). It is most directly inspired by (Cubical) [Agda](https://agda.readthedocs.io/en/latest/getting-started/what-is-agda.html) and [cooltt](https://github.com/RedPRL/cooltt). We use AnTT for the contract and proof layers of [Rattle](../rattle/README.md), our verified Rust-like systems programming language.

AnTT is designed for large-scale verification projects consisting primarily of agent-authored code. This is reflected, e.g., in the design of the implicit and instance solvers, where we favor more predictable algorithms at the cost that the user must sometimes provide additional annotations.[^2]

Features:
- **Expressive types**: AnTT supports indexed and higher inductive types and univalence with computational content. Classical axioms, such as LEM, can be opted into on a project-by-project basis.
- **Good properties**: By design, typing and definitional equality are stable under substitution and conversion. Tactics (such as `rw`, `simp`, or AnTT's linear arithmetic solver, `omega`) implement checking or synthesis rules in the sense of a bidirectional type checker. Tactics can depend on the expected type and the context, but, importantly, unlike in Lean, there is no mutable goal state. Opacity/reducibility is handled via [the _controlled unfolding_ of Gratzer et al.](https://doi.org/10.1017/S0960129525100327), which is more flexible than Lean's `opaque` declarations or Lean modules and not ad hoc like Lean's `@[irreducible]`, which is merely an elaborator hint.
- **Scale**: Type checking is parallel and cached at the declaration level, taking into account whether or not callees were unfolded. Definitions are opaque by default, so that they are not unexpectedly unfolded in such a way as to inhibit caching. On a cold run, AnTT checks [a translation of nearly all of Mathlib](mathlib/README.md) in about six minutes on 16 cores (preliminary).
- **A small kernel**: Unlike (Cubical) Agda, but like many other proof assistants, AnTT features a minimal kernel that rechecks each term produced by its elaborator.
- **Embedding**: AnTT is packaged as a Rust library. A host can add its own modules, syntax, or tactics as plugins or call out to AnTT components such as the parser, elaborator, or kernel. NB: hosts should build AnTT with `overflow-checks = true` so that wrapping arithmetic does not yield proofs of `⊥`.

## Example

Below we show the AnTT code for the type of unordered, finite collections of naturals[^3] and a function summing over such collections:

<picture>
  <source media="(prefers-color-scheme: dark)" srcset="docs/images/example-dark.svg">
  <img src="docs/images/example-light.svg" alt="AnTT code defining the higher inductive type `Bag` and `sum : Bag → ℕ`">
</picture>

<details>
<summary>Copy as text</summary>

```
from std.Nat use add_left_comm, zero, ℕ, ◌+◌
from std.Path use refl, ◌≡◌

infixr 5 ◌∷◌
data Bag : Type 0 where
  [] : Bag
  ◌∷◌ : ℕ → Bag → Bag
  -- A path constructor establishing that `Bag` is unordered
  swap : (x y : ℕ) (xs : Bag) → x ∷ y ∷ xs ≡ y ∷ x ∷ xs

sum : Bag → ℕ
sum [] = zero
sum (x ∷ xs) = x + sum xs
-- Goal               : sum (x ∷ y ∷ xs) ≡ sum (y ∷ x ∷ xs)
