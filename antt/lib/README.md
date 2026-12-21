# lib/ — AnTT's surface library

The first library tree in the sense of `docs/packaging.md` §2.2: a project file
(`antt-project.json`, naming the one library `std`) at its root and modules under `src/`,
their names their paths below it (`Path`, `Circle.Winding`), each named by a `mod` line of its parent,
from the root module `src/Lib.antt` down. Check a module the way any file is
checked — `cargo run -p antt -- check lib/src/Circle.antt` — its imports are read through the
project file; a client mounts this folder as `std` and writes `from std.Path use ◌≡◌, refl, sym`.

Every module here must be admitted in full: the `library_gate` test in
`crates/antt/tests/fixture_gate.rs` (part of `./devloop.sh`) checks each `lib/src/**.antt` and
fails on any rejected or unfinished declaration, so the library never rots behind the language.
A library module carries no `-- expect:` header; what it states is argued in its own comments
and in the kernel-format fixtures it cites, and a computation it relies on is stated as a
judgmental equality (`not_by_transport = refl`), which the gate then guards. One module also pins
a printed normal form the way a surface fixture does — a first line `-- nf: NAME` (below the license head) and a sidecar
`<Name>.nf`, compared by the same gate: `Circle/Winding`, the closed winding numbers, which are
goldens rather than library. Names follow one style: types and modules UpperCamelCase, all else
snake_case, with a dash between two names after which a lemma is named, or behind a type.
A definition is abstract unless it is marked. For a client, what this page says computes does so through an `abbrev`, or under an `unfolding` line where the definition is `unfoldable`. What has neither mark computes only in its module and those below it. In `std` the functions, deciders, eliminators and all that is about paths or accessibility have a mark, but `take_d`. Most lemmas of numbers, lists, options, sums and formers have none. `M.Indexed` and `Quot.FinMap` are used by their laws.

Modules, in dependency order. Those that follow Lean's core library keep its names, in the style above (`port/collections/README.md` says how Lean is rendered), and cite Lean's files in their comments. `std` accepts no axiom.

- `Path` — the path type and its vocabulary: `◌≡◌`, `Path`, `PathP`, `refl`, `sym`, `◌∙◌`, chains `x ≡⟨ p ⟩ y ∎`, `ap`, `fun_ext`, `Σ_path`, `subst`, `transport`.
  Also the connection squares (`conn`, `conn_and`), path induction `path_j`, dependent paths against paths in the end type (`from_path_p`, `to_path_p`) and the groupoid laws.
  Not yet: `sym (sym p) ≡ p`, and `ap` and `sym` over `∙`.
  `transport` and `transport⁻¹` compute under an `unfolding` line.
- `Identity` — the prelude's identity family `Id` against paths: both maps, both round trips, `id_ap` and `id_subst` (they compute at `Prim.refl`), and `id_fun_ext`.
- `HLevel` — propositions and sets: closure under Π, × and Σ, dependent paths and squares in families of propositions, `Discrete`, `Stable`, and Hedberg's theorem `hedberg : Discrete A → IsSet A`.
- `Logic` — `◌↔◌`, `◌≢◌`, the sum `◌⊎◌`, the truncated disjunction `◌∨₁◌`, the truncation's eliminators (`∥∥₁_elim`, `∥∥₁_map`, the element first), `ite` and `dite` over a `Dec`, `Lift`, `Empty` at any level, `Equivalence`.
  The children `Iff`, `Or` and `Dec` hold Lean's namespaces: `Iff.trans`, `Or.inl`, `Dec.em`.
- `Equiv` — `Fiber`, `IsContr`, `IsEquiv` and `◌≃◌` in the shape that the kernel's V type takes, the record `Iso`, `iso_to_equiv` and back, inverses, composites, the congruences of Σ.
  Also contractible types, `equiv_eq` (equivalences with one function are equal) and `fiberwise_IsEquiv`.
- `HProp` — the types `HProp` and `HSet`, `IsProp-prop`, propositional extensionality (`h_prop_ext`, `HProp-ext`) and `HProp-set`.
- `Nat` — `ℕ` in unary with `+ * - ^ / % min max`, the order `◌≤◌` as an inductive family, divisibility, `Fin n`, the decisions (`ℕ_discrete`, `dec_le`), `ℕ_set`, and Lean's lemmas.
  `+` and `*` recurse on the second argument: `n + zero` and `n + suc m` compute, and `zero-add` and `suc-add` are lemmas. The child `Fin` has `Fin.zero` and `Fin.succ`.
- `Nat.Compare` — `compare : (m n : ℕ) → Compared m n`, which is `less`, `same` or `more` with its proof.
- `Nat.Identity` — transport along an equation of numbers that computes: `to_id : m ≡ n → Id ℕ m n` is `Prim.refl` at closed numbers, whatever the path.
  So `id_subst P (to_id p) d` is `d` there, where `subst P p d` at an indexed family stays a coercion (a known fault).
- `Univalence` — `ua e = λ i. V i A B e`, `ua-β`, paths over `ua e`, `path_to_equiv`, equivalence induction `equiv_j`, `ua-id_equiv`, and `univalence : (A ≡ B) ≃ (A ≃ B)`. After redtt's library.
  Not yet: cubical Agda's `univalencePath` and `ua→` family.
- `HLevel.Hierarchy` — `IsOfHLevel n A`, and its closure under retracts, equivalences, paths, Π and Σ; `path_to_prop_prop`: a type has at most one path to a proposition.
- `Bool` — `false` and `true`, the connectives and their laws, `So b = b ≡ true`, `decide`, `Bool-set`.
  The child `Negation` has `not_equiv` and the first computations through univalence, such as `transport (ua not_equiv) true ≡ false` by `refl`.
- `Fin` — Lean's operations on `Fin n`: `last`, the casts, the case principles and induction.
- `Int` — `ℤ` as `pos n` or `negsuc n`, with `+ℤ`, `-ℤ`, `*ℤ`, `neg_ℤ`, `pow`, their laws, induction and `ℤ_set`. It counts in unary: new text takes `native.Int`.
- `Option`, `Sum`, `Ordering` — Lean's `Option`, its lemmas about `◌⊎◌`, and the result of a three-way comparison.
- `List` — lists and Lean's functions on them, over an explicit decision where Lean has `BEq` or a `Bool`-valued test.
  Membership, sublists, permutations and the lexicographic order have two layers: derivations (`Memᴰ`) under a truncation (`Mem`). The head of the file lists what is there.
- `WellFounded` — `Acc`, `WellFounded`, recursion by `fix` with `fix-eq`, strong induction on ℕ, `measure`, the lexicographic orders.
- `Algebra` — the records `Group`, `GroupHom`, `GroupIso` (a carrier is a set), and `loop_group`. The child `Int` has `ℤ+_group`, and `Ring` has `CommRing`, `RingHom` and `IsUnit`.
- `Binary` — numerals in bijective base 2, the path `ℕ≡Bin`, addition and its laws carried along it, and the addition on the digits `◌+ᶠ◌`. After agda/cubical's `Cubical.Data.BinNat.BinNat`.
- `Circle` — `S¹` and `ΩS¹`. The child `LoopSpace` has the cover `Helix`, `winding`, `int_loop`, `ΩS¹≃ℤ` and the isomorphism of groups `ΩS¹-GroupIso-ℤ`.
  The child `Winding` has the goldens: ten winding numbers by `refl`, pinned in `Winding.nf`. `bench/winding.sh` measures longer loops.
- `Torus` — `T² ≃ S¹ × S¹`, both round trips by `refl` case by case, and two goldens.
- `Sip` — the structure identity principle: `sip` turns an equivalence that preserves a structure into a path, where the notion of preserving is univalent (`UnivalentStr`).
  `sns→univalent` proves that from the identity equivalences alone, and `sns→univalent_by` does so with a map of one's own. Instances: pointed types and raw monoids.
  The child `Binary` has the worked case: ℕ and `Bin` are equal raw monoids, and one `subst` carries the laws (`Bin-laws`). After agda/cubical's `Cubical.Foundations.SIP`.
  Not yet: structures put together from smaller ones.

  **A caution to authors: which way to prove a structure univalent.** Write the map outright
  (`sns→univalent_by`) where somebody will COMPUTE through what is carried. Use the plain criterion
  (`sns→univalent`), which makes a map of its own, where it will only be carried and applied. To
  carry and to apply costs next to nothing either way. To compute through a carried law costs as
  follows, in the kernel steps (the figures move with the
  kernel) of `c : subst Code (law n n) zero ≡ zero`, `c = refl`, where `law` is
  the row's commutativity and `Code : Bin → Type 0` is ℕ at each of the three constructors:

  | commutativity on `Bin` at n + n | 0 | 20 | 80 | 160 |
  |---|---|---|---|---|
  | carried along the plain criterion's path | 72,299 | 268,549 | 1,846,098 | 6,162,614 |
  | carried along the path of the outright map (`Bin-laws`) | 2,772 | 61,992 | 562,807 | 1,987,432 |
  | `Binary`'s own `+ᶠ_comm` | 3,091 | 71,231 | 637,997 | 2,244,181 |

  The plain criterion's path holds a composition of types, from `ua-id_equiv`, which is most of what
  is paid at 0 + 0, and an equivalence induction, which multiplies what grows with n (3.1 times
  at 80, by a control that has the induction and not `ua-id_equiv`, and is not in the table). What grows, on every row, grows about with the square of n. A law carried from unary
  numbers runs the unary proof, which by itself at ℕ is nearly half of the second row (262,096 at
  80). The rest is not attributed.
- `HubSpoke` — how a higher inductive type is made a set (`docs/kernel/hits.md`, "Set quotients and set truncation, inside the schema"): by `hub : (S¹ → T) → T` and `spoke : (s : S¹) (f : S¹ → T) → hub f ≡ f s`.
  Proved once, for any `T` with such data: `hub_spoke→set`, and the cases that an eliminator owes, into a family of sets (`set_hub`, `set_spoke`), of propositions (`prop_spoke`), or one set (`rec_hub`, `rec_spoke`).
- `SetTrunc` — `∥ A ∥₂` with its eliminators, and `set_trunc_iso`: a set is its own truncation. Not yet: `∥∥₂_elim` and `∥∥₂_elim_prop` of two arguments.
- `M`, `W` — the M-type of a container, with its operations sealed (`M.Indexed` is the indexed one), and the indexed W-type.
- `Former`, `Mu`, `Sorted` — type formers with finitely many children, their initial algebras, and the same over many sorts.
- `Quot` — the set quotient `Quot R`, written `A / R` with its carrier, under Lean's names: `mk`, and `eq` or
  `sound` for the path between the classes of related elements. R is any relation, at a level of its own.
  `Quot-set`; `rec` into a family of sets, `ind` into a family of propositions, `lift` into a set, and
  `rec_on`, `induction_on`, `lift_on` with the element before the functions; `exists_rep` (every element is
  merely a class); `lift_prop`, which takes a predicate down to the quotient. Over them Lean's `Setoid` and
  `Quotient s`, with the setoid explicit, and `Quotient.exact`: for a relation valued in propositions, equal
  classes are classes of related elements, by eliminating into `HProp`.

  **To authors.** Write functions on a quotient with these eliminators, not by clauses: a function by
  clauses owes the `hub` and `spoke` cases each time, and one of two quotients owes them for each
  argument, with a helper for the `eq` case: that is `Quot.Lemmas`' `lift₂`. `mk a` does not say which R, so
  `mk a ≡ mk b` alone is refused. Write the type, `◌≡◌ {A = A / R} (mk a) (mk b)`, or let one side
  have a known type. (An `eq a b r` under `sym`, or first under `◌∙◌`, does not need the type
  named: its check waits for the rest of the application, `docs/elaborator/s4` §4.5.) Likewise a λ given to
  `lift` or `map` that projects from its binder, builds a tuple, or takes the relation's proof apart
  waits until the element or the type expected of the whole says what A and R are (and, for a tuple given
  to `map`, until the type expected says what B is). It is refused only where neither says so. Then use `lift_on` or
  `map_on S x`, or name the relations, `lift {r = R} …`, `map {ra = R} {rb = S} …`, or write the
  binders' types, `λ (x : A). …`, or give the function a signature of its own, as `Quot.Int` does
  with `add`. `ind`, `ind₂` and `ind₃` read their motive off the type expected; where AnTT asks for a part of it,
  name it, `ind {β = …}`, `ind₂ {δ = …}`, as `kernel_map-injective` does.
- `Quot.Lemmas` — `ind₂`, `ind₃`; `lift₂`, which asks that each relation be respected with the other argument
  held; `map`, `map₂` between quotients, and `map_on S x …` with the element before the functions. For an
  equivalence relation (`Logic`'s `Equivalence`) valued in propositions: `effective : mk a ≡ mk b → R a b`,
  `effective_equiv`, and `discrete`, decidable equality from a decidable R. After
  agda/cubical's `Cubical.HITs.SetQuotients` and mathlib's `Data/Quot.lean`.
  **Split quotients**: a `Normalizer R` is a function `nf` with `R a (nf a)` and `R a b → nf a ≡ nf b`.
  Over a set it gives what a quotient as such has not, a function back, `representative : A / R → A`,
  which on a class computes to `nf`, with `mk-representative`; and `split_iso`,
  `split_equiv : A / R ≃ Normal N`, the quotient is the type of normal forms `(a : A) × (nf a ≡ a)`.
  **Kernel quotients**: `Kernel f a a'` is `f a ≡ f a'`. For `f` into a set the induced `kernel_map` is
  injective (`kernel_map-injective`), which is an extensionality theorem for the quotient.
  `kernel_lift f f' g g' h` takes a function `g` down to the quotients from one lemma
  `h : f' (g a) ≡ g' (f a)`, with no proof that `g` respects the relations; `kernel_lift₂` does so for an
  operation of two arguments; `kernel_map-lift` and `kernel_map-lift₂` say what `kernel_map` sees of them.
  Not yet: the universal property as an equivalence; quotients of quotients; `rec` of two arguments;
  effectiveness up to truncation for a relation not valued in propositions (cubical's
  `isEquivRel→TruncIso`), and with it `discrete` for such a relation.
- `Quot.Int` — the integers as differences of naturals (HoTT Book §6.10; cubical Agda's
  `Data.Int.MoreInts.DiffInt`), `ℤ' = (ℕ × ℕ) / ◌~◌` with `(a, b) ~ (c, d)` when `a + d ≡ c + b`. `~-Equivalence`, so `ℤ'_effective` and `ℤ'_discrete`. Addition and negation are
  written on pairs with no case distinction (`◌+'◌`, `neg'`, by `map₂` and `map`, with three short
  lemmas that they respect the relation), and the laws of `ℤ'_group` and `+'_comm` come from ℕ's.
  `ℤ'-Iso-ℤ` onto `Int`'s ℤ by `◌⊖◌`, which respects the relation with no case on the sign (by `⊖_cancel`);
