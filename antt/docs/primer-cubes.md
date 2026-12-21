# AnTT: cubes. A page for an agent that proves with squares, dependent paths and higher inductive types

Read `docs/primer.md` first.
This page has the cubical notation, which that one leaves out.
The examples and most forms below stand, checked, in `docs/primer/src/Cubes.antt`, and `crates/antt/tests/primer.rs` holds this page to what AnTT does.
In a library, the neighbors' bodies are the best account of the notation in use.
The reference is `docs/surface-syntax.md`; its §1.6 gives AnTT's forms for cubical Agda's `I`, `i0`, `Partial`, `inS`, `transp`, `hcomp` and `Glue`.

## The forms

- **Dimensions.**
  `𝕀` has `0`, `1` and variables, and there is no `∧`, `∨` or reversal on dimensions.
  The reversal of a path is `sym p`.
  The connection is `conn p i j` (`std.Path`), with three faces, `i = 0 ↦ x | j = 0 ↦ x | i = 1 ↦ p j`; at `j = 1` it is not `p i`.
  (`std.Path` also has `conn'` and the four-sided `conn_and`, which has the faces of Agda's `p (i ∧ j)`.)
  For `~ i`, `i ∧ j` and `i ∨ j` over lines, `port/cubical/src/Cubical/Core/Everything.antt` has `rev`, `meet` and `join`.
- **Extension types.**
  `(i j : 𝕀) → A [ i = 0 ↦ t | j = 1 ↦ u ]` is a function of dimensions with stated values on faces; the bracket is a system.
  `x ≡ y` and `PathP A x y` are defined so.
  It is built by `λ i j. t` and used by application, also at `0` and `1`: `s 0 j` computes to the stated face.
  A part of a cube is a path: `λ i. s i 1`.
  With an empty bracket, `(i : 𝕀) → A [ ]`, it is the type of lines in `A`.
  With NO bracket, `(i : 𝕀) → A` is a plain function from the interval.
  A definition or an argument may be declared at `(i : 𝕀) → A` with no bracket.
  But such a type is a pretype, not a type in a universe.
  A pretype `(i : 𝕀) → A` cannot be a field or a parameter of a record or data type, an index, or a part of `×`.
  It can be a parameter of a `mod _` section; a `record` or `data` declared inside that section is then refused.
  A pretype `(i : 𝕀) → A` has no `coe` or `hcom`.
  There is no `≡` between two such functions.
  A pretype `(i : 𝕀) → A` cannot be given for an `(X : Type ℓ)`.
- **Faces** are `i = 0`, `i = 1`, `i = j`, joined by `∨` and `∧`; `∀ j. φ` holds where `φ` holds at every `j`.
  The three signs are names of `Prim.Cof`: in a file that gives one another meaning, write `φ Prim.Cof.∧ ψ`, or `from Prim.Cof use ∧ as ⋏`.
  The face that never holds is `0 = 1`, and its system is `[ ]`.
  An extension type's faces name only its own dimensions (`ExtBoundaryScope`).
  A path constructor's face is one equation, with no `∨` or `∧` (`InvalidSignature`).
  What stands on that face goes through no definition, such as `sym`: write the `hcom` out, as the refusal shows (`NotASignature`).
  A face may also be a variable `φ : 𝔽` in `hcom`, `com`, `[ φ ] → A` and a subtype `A [ φ ↦ a ]`; a subtype may name outer dimensions too.
  In `i = 0 ↦ t`, `t` is checked with `i = 0` in force.
  A system may run over lines, each beginning with `|`.
  As a function's argument it stands in parentheses; after `hcom` or `com` it doesn't.
- **`hcom r s cap [ φ ↦ k. tube | ψ ↦ _. tube ]`** composes from `r` to `s` in the type expected.
  The cap comes before the tubes, no type is written, and each tube binds the direction (`_.` if it does not use it).
  Each tube must start at the cap (at `k = r`), and tubes must agree where their faces overlap; the refusal is `BoundaryMismatch` and names the face.
  On `φ` the whole is the tube at `s`; at `s = r` it is the cap.
  With no tube, `hcom 0 1 a [ ]` is not `a` at a variable, of `ℤ` or `Bool` too, nor at a constructor of a higher inductive type: the path is `λ k. hcom k 1 a [ ]`.
  A coercion along `p ∙ q` or `sym p` between types leaves such terms, so `refl` fails at a variable: use `subst-∙`, and write `subst⁻¹ P p` for `subst P (sym p)` (`std.Path`).
- **Fillers.**
  `r` and `s` may be variables.
  The same `hcom` with its target a variable is its filler, here the square from `p` to the composite:

```antt
then {a = a} p q = λ i. hcom 0 1 (p i) [ i = 0 ↦ _. a | i = 1 ↦ k. q k ]
```

```antt
unfolding then
then_filler {a = a} p q = λ j i. hcom 0 j (p i) [ i = 0 ↦ _. a | i = 1 ↦ k. q k ]
```

- **`coe r s (k. A) a`** takes `A` at `r` to `A` at `s`.
  The family is a binder `(k. A)`, not a λ (`PathP` takes a function, `λ i. A`).
  `coe r r` is the identity by computation.
  `coe 0 1 (_. A) a` is `a` by computation at a data type such as `ℕ`, but at a variable `A` it is not `a`: the path is `λ k. coe k 1 (_. A) a`.
  A variable `a` does not come back either at a data type with a parameter (a `mod _` one too) or an index (`List ℕ`, `Fin 3`), or with an indexed type in its `mutual` block.
  The dependent path from `a` to where it is carried is `λ i. coe 0 i (k. A k) a`.
  At a data type `X` with indices, such as `Id`, `coe r s (k. X p e) t` computes to `fcoe r s (k. X p' e') (tcoe r s (k. X p) t)`.
  `tcoe` moves `t` along the parameters `p`. `fcoe` then moves it between indices, at the parameters `p'` that the line has at `s`, and stays as it is until something matches on it.
  Computing through such matches can meet the step limit at three elements (`primer-pitfalls.md` §6.6): take the `subst` away first, as by `ap f (subst_refl …)`.
  You will meet the two in goals and in what `antt nf` prints, and AnTT reads them back; write `coe`.
  But in a path constructor's face write `fcoe` to move a constructor or a recursive field between indices: `coe` is refused around them.
- **`com r s (k. A) cap [ … ]`** is `hcom` in a family that varies.
- **Path constructors.**
  A `data` may declare them, of one dimension or more; one dimension may be written `x ≡ y`, and at an index `Path (T n) x y`.
  Written without its one dimension, such a constructor is the path that its signature states (`round ∙ round`).
  So its arguments can't depend on what is missing, and the ends can decide a `_` (`comm a b _`).
  Nor can its type's parameters: where they vary along the path, as in `Σ_path e (wrap 0)`, write `λ i. wrap 0 i`.
  For another type, such as a line, write `λ i. round i`; the cubical port's `rev`, `meet` and `join` take lines.
  A clause over it has the dimension in scope, and at its ends it must compute to the clauses for the points (`BoundaryMismatch` if not).
  In that clause a call at an end, `f here` under `round i`, is not structural: write that end's right side again, or as a function of its own; or use an eliminator into propositions.
  At a type with an index leave the index unmatched, `f _ (cons r) = suc (f _ r)`, and define the function at a variable index: at `T 1` or `T (suc n)` it can be far slower.
  Match nested patterns, or a second argument of such a type, in functions of their own.
  Clauses over a square, and above all at a fixed index over an end that is an `hcom` or a `coe`, can be slow or refused: write `elim t as (λ n x. …)`, the motive over every index.
  The statement of a β-rule, `ap (rec b l) round ≡ l`, needs `rec` to compute in the signature: mark it `abbrev`, or write `unfold rec in` and the line `unfolding rec`.

```antt
data Ring : Type 0 where
  here : Ring
  round : (i : 𝕀) → Ring [ i = 0 ↦ here | i = 1 ↦ here ]
```

```antt
back : Ring → Ring
back here = here
back (round i) = sym round i
```

- **Set truncation and set quotients.**
  The type `T` that is being declared may stand in a constructor's type only in two places.
