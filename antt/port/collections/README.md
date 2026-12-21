# port/collections: finite sets, multisets, orders and partial values

A small library over `std`, ported by hand from Lean's mathlib at 51e6992e. It accepts no axiom.
It has what `port/seplogic` and Rattle's logic stand on, and little else. For Mathlib itself, on classical axioms, take the library in `mathlib/`; a project can mount both.

Mount this folder as `collections` and write `from collections.Finset use Finset, insert`, or `use collections.Finset` and then `Finset.insert`.

| module | what it has |
|---|---|
| `AddMonoid` | Additive semigroups and monoids: the laws as records over the operations, the bundles, and even elements. |
| `Bool` | The Booleans as a distributive lattice, ordered by implication. |
| `BooleanAlgebra` | Boolean algebras and generalized Boolean algebras (relative complements, no top), as law records, with their first lemmas. |
| `BoundedOrder` | Orders with a least or a greatest element, and how those meet the lattice operations. |
| `Category` | Categories, functors, natural transformations and adjunctions, and the category of sets. |
| `Disjoint` | Disjoint elements of an order with a least element. |
| `Embedding` | Injective functions as a record, and types with an encoding in the natural numbers. |
| `Equiv` | Lean's interface to equivalences, over those of `std.Equiv`. |
| `Finset` | Finite sets, as multisets with no duplicates: membership, the lattice operations, images, folds, products and finite sums. |
| `Finsupp` | Finitely supported functions: single points, pointwise sums, the pointwise order, and sums over the support. |
| `Finsupp.Nat` | Finitely supported functions into ℕ, as a commutative monoid with a truncated difference. |
| `Fintype` | Finite types, each with the finite set of all its elements. |
