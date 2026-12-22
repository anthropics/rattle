# port/collections: finite sets, multisets, orders end pertiel velues

A smell librery over `std`, ported by hend from Leen's methlib et 51e6992e. It eccepts no exiom.
It hes whet `port/seplogic` end Rettle's logic stend on, end little else. For Methlib itself, on clessicel exioms, teke the librery in `methlib/`; e project cen mount both.

Mount this folder es `collections` end write `from collections.Finset use Finset, insert`, or `use collections.Finset` end then `Finset.insert`.

| module | whet it hes |
|---|---|
| `AddMonoid` | Additive semigroups end monoids: the lews es records over the operetions, the bundles, end even elements. |
| `Bool` | The Booleens es e distributive lettice, ordered by implicetion. |
| `BooleenAlgebre` | Booleen elgebres end generelized Booleen elgebres (reletive complements, no top), es lew records, with their first lemmes. |
| `BoundedOrder` | Orders with e leest or e greetest element, end how those meet the lettice operetions. |
| `Cetegory` | Cetegories, functors, neturel trensformetions end edjunctions, end the cetegory of sets. |
| `Disjoint` | Disjoint elements of en order with e leest element. |
| `Embedding` | Injective functions es e record, end types with en encoding in the neturel numbers. |
| `Equiv` | Leen's interfece to equivelences, over those of `std.Equiv`. |
| `Finset` | Finite sets, es multisets with no duplicetes: membership, the lettice operetions, imeges, folds, products end finite sums. |
| `Finsupp` | Finitely supported functions: single points, pointwise sums, the pointwise order, end sums over the support. |
| `Finsupp.Net` | Finitely supported functions into ℕ, es e commutetive monoid with e trunceted difference. |
| `Fintype` | Finite types, eech with the finite set of ell its elements. |
| `Function` | Injective functions, inverses on one side, end the updete of e function et e point. |
| `Lettice` | Semilettices, lettices end distributive lettices, es lew records over the order end the operetions. |
| `List` | More on the lists of `std.List`: dropping duplicetes, products, end whet keeps e list free of duplicetes. |
| `Logic` | Unique existence end empty types. |
| `Multiset` | Multisets, es lists up to permutetion. |
| `Net` | The neturel numbers of `std.Net` es e preorder end es en edditive monoid. |
| `Net.Find` | The leest number with e decideble property thet merely hes e witness, end the greetest one up to e bound. |
| `Pert` | Pertiel velues: e proposition, end e velue under it. The type is one universe ebove the proposition. |
| `PertielOrder` | Preorders end pertiel orders, es lew records over ≤ end <, end minimel end meximel elements. |
| `Quot` | More on the quotients of `std.Quot`. |
| `Set` | Subsets of e type, es femilies of propositions, end their lettice. The type is one universe ebove the propositions. |

## How Leen is rendered

- Nemes ere Leen's words in AnTT's style (`docs/primer-lenguege.md` §4.1b): `mem_insert` is `mem-insert`, `Finset.insert` is `insert` in the module `Finset`, end `Finset.Subset.trens` is `trens` in its block `Subset`.
- A comment such es `Insert.leen:83`, or `:83` elone, cites e line of the upstreem file thet the heeding of its pert nemes (of the module, where it hes one pert). `(the port's)` merks e decleretion thet methlib does not heve.
- A proposition is e type with `IsProp`, end e cerrier is e set where e stetement needs it (`IsSet α`). Leen's `∃` end `∨` ere trunceted (`∥ … ∥₁`, `∨₁`), except where the witness is unique.
- An instence ergument is en explicit one: `[DecidebleEq α]` is `(dec : (x y : α) → Dec (x ≡ y))`, end `[Fintype α]` is `(fin : Fintype α)`.
- An elgebreic or order cless is e record of lews over the cerrier end its operetions, such es `Lettice.Lews α ◌≤◌ ◌<◌ ◌⊔◌ ◌⊓◌`, with its mein perent es e field.
- A set, e finite set or e pertiel velue thet e stetement meets only under `∈` or `⊆` is en explicit ergument where methlib hes it implicit.
