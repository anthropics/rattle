# Raw terms

*The grammar that every term handed to a door is held to before it is typed, and the rule for text under a cofibration that cannot hold. It is App. B's rule, so that plugins and other things that generate core terms need not take care when they substitute under possibly false faces. The notation is `core.md`'s, "Raw syntax".*


## 1. The rule

1. **Every door that types an item walks each term of the item once, whole, against the grammar below, before it types or evaluates that term.** Text that is no raw term of the class that its place asks for is refused. The walk does not ask whether a face can hold.
2. **A premise under `[φ]` runs once for each disjunct of φ that the context allows, and with none it holds.**

(A *door* is a call of the kernel that admits an item or answers a closed question: `interface.md`. An *item* is a definition, a proposition symbol, a data or record declaration, or such a question's statement. A *visit* is one run of a premise under one disjunct: `theory.md`, R3.) That the walk comes before typing, and the form in which a face's arities are counted, are our choices.

So text under a false face must be a raw term of the grammar, and it is not typed. `hcom 0 1 A [0 = 1 ↦ z. Type 0] a` is accepted wherever `hcom 0 1 A [] a` is, and the two are equal. `hcom 0 1 A [0 = 1 ↦ z. 𝕀] a` is refused: `𝕀` is no term.

This is the rule of Angiuli's thesis, App. B (p. 159): `Ψ ∣ 0 = 1 : 𝕀  /  Ψ ∣ Γ ⊢ J`, where J "abbreviates any typehood, membership, or equality judgment" over raw terms of the appendix's grammar. In Sterling's thesis every sort is a singleton under ⊥ ((6.2∗11), (6.2∗14)), so all such text denotes the one element, which `[]` also names (`theory.md`, R3).

## 2. Classes

**A variable has one of four classes, which its binder writes.**

| class | bound by |
|---|---|
| dimension | `λ𝕀 i.`, `⟨i⟩`, each binder of `Ext (ī).`, a bare binder `z.` (a line, a tube), a Π whose domain is written `𝕀`, a constructor's dimension |
| cofibration | `λ𝔽 α.`, a Π whose domain is written `𝔽` |
| proof | `λ[φ].`, a Π whose domain is written `[φ]` |
| term | every other binder: `λx.`, `let`, an earlier field in a record type, a Π over anything else, a parameter, an index, a field |

Levels are a class of their own. They stand only where the grammar writes ℓ, and no term variable ranges over them.

**A place asks for one of seven classes of text.**

| place | what may stand there |
|---|---|
| r, a dimension | `0`, `1`, a dimension variable |
| φ, a cofibration | `r = s`, `φ ∧ ψ`, `φ ∨ ψ`, `⊤`, `⊥`, `Υ c`, a cofibration variable |
| t, a term | a term variable, and every former of section 3 that is marked t |
| K, a type or pretype | a term, and the four formers marked K |
| D, a domain | a type or pretype, and `𝕀`, `𝔽`, `[φ]` |
| N, an argument | a term, a dimension, a cofibration, or `*` |
| S, the line of a `tcoe` | `X{ℓ̄} p̄`, the name of a data sort and terms. No variable has this class |

A proof variable may stand nowhere: a proof is written `*` and nothing else. A Kan type is a term (but for one corner: the last bullet of section 3).

## 3. The formers

Each row gives the places at which the former may stand and the class of each of its own places. "t under i" is a term in the scope of one more variable, the dimension i.

| former | stands at | its places |
|---|---|---|
| `(x : A) → B` | t | A and B are t; x is a term |
| `(x : D) → K` | K | x has the class that D's text shows (section 2) |
| `K [φ ↦ u]` | K | K, φ, t |
| `[φ₁ ↦ u₁ ∣ …]` | t, with each u at t; K, with each u at K | each φₖ is φ |
| `let x : K = u in v` | t, with v at t; K, with v at K | K, t; x is a term |
| `c{ℓ̄}` (a definition; a constructor that has dimensions), `Type ℓ`, `X{ℓ̄}`, `elim_X{ℓ̄, κ}`, `R{ℓ̄}`, a native literal | t | levels |
| `the K u` | t | K, t |
| `λx. u`; `λ𝕀 i. u`, `⟨i⟩ u`; `λ𝔽 α. u` | t | t under x; under i; under α |
| `λ[φ]. u` | t | φ; t under a proof variable |
| `u N` | t | t, N |
| `X{ℓ̄} p̄`, a form of its own that is written like an application | S | levels; each of p̄ is t |
| `{f₁ : A₁; …}` | t | each Aₖ is t under the earlier fields |
