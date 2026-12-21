

















  (`std.Path` also has `conn'` and the four-sided `conn_and`, which has the faces of Agda's `p (i ∧ j)`.)
  `(i j : 𝕀) → A [ i = 0 ↦ t | j = 1 ↦ u ]` is a function of dimensions with stated values on faces; the bracket is a system.
  `coe 0 1 (_. A) a` is `a` by computation at a data type such as `ℕ`, but at a variable `A` it is not `a`: the path is `λ k. coe k 1 (_. A) a`.
  `coe r r` is the identity by computation.
  `r` and `s` may be variables.
  `std.Circle` has the circle, and `std.HubSpoke` the proof `hub_spoke→set`.
  `std.HubSpoke` also has the cases for `hub` and `spoke` that an eliminator needs.
  `tcoe` moves `t` along the parameters `p`. `fcoe` then moves it between indices, at the parameters `p'` that the line has at `s`, and stays as it is until something matches on it.
  `trunc : IsProp T` is refused too: write `trunc : (x y : T) → x ≡ y`.
  `ua e` is `λ i. V i A B e` (`std.Univalence`).
  `x ≡ y` and `PathP A x y` are defined so.
  `𝕀` has `0`, `1` and variables, and there is no `∧`, `∨` or reversal on dimensions.
  A `data` may declare them, of one dimension or more; one dimension may be written `x ≡ y`, and at an index `Path (T n) x y`.
  A clause over it has the dimension in scope, and at its ends it must compute to the clauses for the points (`BoundaryMismatch` if not).
  A coercion along `p ∙ q` or `sym p` between types leaves such terms, so `refl` fails at a variable: use `subst-∙`, and write `subst⁻¹ P p` for `subst P (sym p)` (`std.Path`).
  A definition or an argument may be declared at `(i : 𝕀) → A` with no bracket.
  A face may also be a variable `φ : 𝔽` in `hcom`, `com`, `[ φ ] → A` and a subtype `A [ φ ↦ a ]`; a subtype may name outer dimensions too.
  A part of a cube is a path: `λ i. s i 1`.
  A path between paths, `p ≡ q`, is two paths: the left may bind the outer dimension alone.
  A path constructor that is short of its dimension states the path that it is, so `round ≡ round` is read.
  A path constructor's face is one equation, with no `∨` or `∧` (`InvalidSignature`).
  A pretype `(i : 𝕀) → A` cannot be a field or a parameter of a record or data type, an index, or a part of `×`.
  A pretype `(i : 𝕀) → A` cannot be given for an `(X : Type ℓ)`.
  A pretype `(i : 𝕀) → A` has no `coe` or `hcom`.
  A recursive call in such a clause writes its dimensions, `rests n i`, or leaves them all out and is the path, as in `(turns n ∙ round) i`.
  A statement that must compute through a definition to be well typed can name it at its head: `unfold double in winding (ap double loop) ≡ pos 2`.
  A system may run over lines, each beginning with `|`.
  A type is made a set by a hub and spokes over the circle, `S¹`.
  A variable `a` does not come back either at a data type with a parameter (a `mod _` one too) or an index (`List ℕ`, `Fin 3`), or with an indexed type in its `mutual` block.
  An extension type's faces name only its own dimensions (`ExtBoundaryScope`).
  As a function's argument it stands in parentheses; after `hcom` or `com` it doesn't.
  At a data type `X` with indices, such as `Id`, `coe r s (k. X p e) t` computes to `fcoe r s (k. X p' e') (tcoe r s (k. X p) t)`.
  At a type with an index leave the index unmatched, `f _ (cons r) = suc (f _ r)`, and define the function at a variable index: at `T 1` or `T (suc n)` it can be far slower.
  Beside a hypothesis `[ φ ] →` of its own signature, clauses that match are refused (`NotYetSupported`).
  But in a path constructor's face write `fcoe` to move a constructor or a recursive field between indices: `coe` is refused around them.
  But such a type is a pretype, not a type in a universe.
  Clauses over a square, and above all at a fixed index over an end that is an `hcom` or a `coe`, can be slow or refused: write `elim t as (λ n x. …)`, the motive over every index.
  Computing through such matches can meet the step limit at three elements (`primer-pitfalls.md` §6.6): take the `subst` away first, as by `ap f (subst_refl …)`.
  Each tube must start at the cap (at `k = r`), and tubes must agree where their faces overlap; the refusal is `BoundaryMismatch` and names the face.
  Every clause binds as many (`NotExactSplit` if not).
  For `~ i`, `i ∧ j` and `i ∨ j` over lines, `port/cubical/src/Cubical/Core/Everything.antt` has `rev`, `meet` and `join`.
  For a set quotient use `Quot r` of `std.Quot`, built this way.
  For another type, such as a line, write `λ i. round i`; the cubical port's `rev`, `meet` and `join` take lines.
  here : Ring
  However, where nothing around tells the type, a path constructor of a data type that has a parameter is not read in this way (`CannotInfer`).
  hub : (S¹ → Flat) → Flat
  In `i = 0 ↦ t`, `t` is checked with `i = 0` in force.
  In `λ i. (?, b)`: none.
  In that clause a call at an end, `f here` under `round i`, is not structural: write that end's right side again, or as a function of its own; or use an eliminator into propositions.
  It can be a parameter of a `mod _` section; a `record` or `data` declared inside that section is then refused.
  It has `Quot.mk`, `Quot.sound`, `Quot-set`, `Quot.lift` into a set and `Quot.ind` into propositions.
  It is built by `λ i j. t` and used by application, also at `0` and `1`: `s 0 j` computes to the stated face.
  Match nested patterns, or a second argument of such a type, in functions of their own.
  No later field's type may mention a field whose type ends in `T` in this way.
  Nor can its type's parameters: where they vary along the path, as in `Σ_path e (wrap 0)`, write `λ i. wrap 0 i`.
  Nor is one of a data type that has a level or an index, nor one that has more than one dimension. A `mod _` parameter counts.
  On `φ` the whole is the tube at `s`; at `s = r` it is the cap.
  On the left each clause must itself meet the ends that the type states (`BoundaryMismatch` if not).
  Or on the left, beside the patterns, as in `rests (suc n) i = …`: all the dimensions of the path or square, or none (`ExpectedFunctionType`).
  pt : Flat
  round : (i : 𝕀) → Ring [ i = 0 ↦ here | i = 1 ↦ here ]
  Short of a field too, it is a function into such paths: with `mer : (n : ℕ) (i : 𝕀) → S [ … ]`, `ap mer p` and `map mer l` are read where the result's type is known.
  So `trunc : IsSet T` is refused (`NotASignature`), and so is `trunc : (x y : T) (p q : x ≡ y) → p ≡ q` (`NotStrictlyPositive`).
  So its arguments can't depend on what is missing, and the ends can decide a `_` (`comm a b _`).
  So leave the hole in the last tube.
  spoke : (s : S¹) (f : S¹ → Flat) (i : 𝕀) → Flat [ i = 0 ↦ hub f | i = 1 ↦ f s ]
  Such a square is a different type from a `PathP` of paths: `λ i j. h i j` turns one into the other.
  That is not needed where no type is expected and its arguments tell the parameter, as in `let p = squash x y`; `squash x y ≡ squash x y` wants it.
  The `e` is an equivalence as `std.Equiv` states it. Its `IsContr A` is `(c : A) × ((x : A) → x ≡ c)`, the reverse of the cubical library's.
  The boundary solves no `_`: in `h _ _ i` write the ends that the hole shows.
  The cap comes before the tubes, no type is written, and each tube binds the direction (`_.` if it does not use it).
  The case for `hub` is `set_hub`.
  The case for `spoke` is `set_spoke` for an eliminator into sets, or `prop_spoke` for an eliminator into propositions.
  The connection is `conn p i j` (`std.Path`), with three faces, `i = 0 ↦ x | j = 0 ↦ x | i = 1 ↦ p j`; at `j = 1` it is not `p i`.
  The dependent path from `a` to where it is carried is `λ i. coe 0 i (k. A k) a`.
  The face that never holds is `0 = 1`, and its system is `[ ]`.
  The family is a binder `(k. A)`, not a λ (`PathP` takes a function, `λ i. A`).
  The first place is at the end of a field's type, which means the field's type is `T`, or `B → T` with no `T` in `B`.
  The reversal of a path is `sym p`.
  The same `hcom` with its target a variable is its filler, here the square from `p` to the composite:
  The second place is as the constructor's own target.
  The statement of a β-rule, `ap (rec b l) round ≡ l`, needs `rec` to compute in the signature: mark it `abbrev`, or write `unfold rec in` and the line `unfolding rec`.
  The target is `T` or a path in it.
  The three signs are names of `Prim.Cof`: in a file that gives one another meaning, write `φ Prim.Cof.∧ ψ`, or `from Prim.Cof use ∧ as ⋏`.
  The type `T` that is being declared may stand in a constructor's type only in two places.
  There is no `≡` between two such functions.
  There name the arguments and match in the body, `h φ b = elim b [ … ]`; the hypothesis takes no pattern.
  There write the `{A = …}` for such a path constructor too.
  What stands on that face goes through no definition, such as `sym`: write the `hcom` out, as the refusal shows (`NotASignature`).
  Why: `docs/kernel/hits.md`, "Set quotients and set truncation, inside the schema".
  With an empty bracket, `(i : 𝕀) → A [ ]`, it is the type of lines in `A`.
  With NO bracket, `(i : 𝕀) → A` is a plain function from the interval.
  With no constructor pattern the left is fine too: `flat p i j = p j`.
  With no tube, `hcom 0 1 a [ ]` is not `a` at a variable, of `ℤ` or `Bool` too, nor at a constructor of a higher inductive type: the path is `λ k. hcom k 1 a [ ]`.
  Write `use std.Quot` beside `from std.Quot use Quot, Quot-set`: `sound`, `lift` and `ind` are the module's.
  Write `◌≡◌ {A = a ≡ b} … …`.
  Written without its one dimension, such a constructor is the path that its signature states (`round ∙ round`).
  You will meet the two in goals and in what `antt nf` prints, and AnTT reads them back; write `coe`.
# AnTT: cubes. A page for an agent that proves with squares, dependent paths and higher inductive types
## How to fill a square
## Printed is not written
## The forms
## What a hole shows
- **`coe r s (k. A) a`** takes `A` at `r` to `A` at `s`.
- **`com r s (k. A) cap [ … ]`** is `hcom` in a family that varies.
- **`hcom r s cap [ φ ↦ k. tube | ψ ↦ _. tube ]`** composes from `r` to `s` in the type expected.
- **Dimensions.**
- **Extension types.**
- **Faces** are `i = 0`, `i = 1`, `i = j`, joined by `∨` and `∧`; `∀ j. φ` holds where `φ` holds at every `j`.
- **Fillers.**
- **Path constructors.**
- **Set truncation and set quotients.**
- **Univalence:** `V r A B e`, `vin r a b`, `vproj r v e`.
- `rw` and `simp` find no `p ∙ q` or `sym p` under `subst` or `coe`: write `ap (λ r. subst P r u) (law p)`, or `cc (law p)` if the goal says `subst`.
- A constructor that is a square has an extension type, `sq : (i j : 𝕀) → T [ … ]`; `PathP` and `p ≡ q` are refused there.
- A function that matches on a constructor and lands in a path or a square binds its dimensions on the right, as in `turns (suc n) = λ i. …`.
- A function with an argument `φ : 𝔽` may match by clauses.
- An index of a path constructor names none of its dimensions: put `fcoe` in a face.
- As the body of a path constructor's clause: `boundary` from the clauses for its ends.
- In `λ i. (a, λ j. ?)`: the faces of `j` only, which looks complete and is not.
- In `… ≡ …` a λ takes its type from the other side: `(λ i. p i) ≡ p` is read, and `(λ i. …) ≡ (λ i. …)` is refused (`ExpectedFunctionType`).
- In a tube: `given φ`, and `boundary` with the cap at `k = r` and the EARLIER tubes that meet `φ`; not the later tubes, nor what the far end must meet.
- Under `λ i j.`, or after `name p i j =`: every face.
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
`cap` is a name of the prelude: where a file's own `cap` means something else, AnTT prints `Prim.cap v`.
`vin r a b` prints with its V type in a typed `let`: `let x : V r A B e = vin r a b in x`.
`vproj r v e` is printed as you write it where the text of `v` tells its type, and else with that type in a `let`: `vproj r (let x : V r A B e = v in x) e`.
A composition is printed as you write it, `hcom 0 1 cap [ i = 0 ↦ x. t | i = 1 ↦ j. u ]`.
A goal may write it with your `◌≡◌`, where the check has opened that `◌≡◌` and the ends tell the type.
A system and `[ φ ] → A` are printed as you write them.
A written `com` comes back as an `hcom` of `coe`s.
A λ over a dimension, a path applied to one and a path constructor are mostly printed as you write them (`primer-goals.md`, "How terms are printed").
An element of a composite type, `hcom r s A [ φ ↦ z. B ]`, is a pair of its sides and its cap, `([ φ ↦ u ], a)`, and `cap v` takes the cap of one.
An extension type that is a path's is printed as `Path A a b`, which is a name of the prelude.
At `[ φ ] → [ ψ ∨ χ ] → A` a system is printed under the first face: `[ φ ↦ [ ψ ↦ a | χ ↦ b ] ]`.
back (round i) = sym round i
back : Ring → Ring
back here = here
Both are printed so where the text tells the composite type, and else with that type in a `let`.
But goals and messages show the type under a face with `∨` for each side: `[ φ ∨ ψ ] → [ φ ↦ A | ψ ↦ A ]`, which reads back.
Choose a cap.
data Flat : Type 0 where
data Ring : Type 0 where
Flat-set : IsSet Flat
Flat-set = hub_spoke→set Flat hub λ s f i. spoke s f i
For each face write a line in `k` from the cap to what the boundary asks there: those are the tubes.
Goals print kernel terms, mostly as you write them.
In a library, the neighbors' bodies are the best account of the notation in use.
In the core text format, which `antt print` writes, `⟨i⟩ t` is `λ i. t`.
It is also wherever AnTT prints in full: the part in which a text is cut, and a refusal that the kernel words itself.
Most extension types and subtypes are also printed as you write them.
Over a line of types that varies, a path's extension type is printed as you write it, `(i : 𝕀) → A [ i = 0 ↦ a | i = 1 ↦ b ]`.
Put a hole under `λ i j.` and read its `boundary` line, which has every face.
Read `docs/primer.md` first.
So a file reads `Path A a b` as that path type, unless the file's own `Path` means something else; there AnTT prints `Prim.Path A a b`.
So are `V`, `vin` and `vproj`.
That holds where AnTT prints in full too: you cannot write any of `in_s a`, `out_s s`, `u *` and `λ [φ]. u`.
That is where a metavariable stands in the type, and where AnTT synthesizes a type, such as at the scrutinee of an `elim`.
The examples and most forms below stand, checked, in `docs/primer/src/Cubes.antt`, and `crates/antt/tests/primer.rs` holds this page to what AnTT does.
The reference is `docs/surface-syntax.md`; its §1.6 gives AnTT's forms for cubical Agda's `I`, `i0`, `Partial`, `inS`, `transp`, `hcomp` and `Glue`.
then {a = a} p q = λ i. hcom 0 1 (p i) [ i = 0 ↦ _. a | i = 1 ↦ k. q k ]
then_filler {a = a} p q = λ j i. hcom 0 j (p i) [ i = 0 ↦ _. a | i = 1 ↦ k. q k ]
There `p @ i` is `p i`, and `push {ℓ} A B C f g a i` is `push a i`.
This covers `in_s`, `out_s`, a face's proof, and the binder of a partial element.
This page has the cubical notation, which that one leaves out.
unfolding then
What AnTT puts in for you is not printed either.
Where AnTT cannot leave a composition's type out, it prints the type too, in a `let`: `let x : A = hcom 0 1 cap [ … ] in x`.
