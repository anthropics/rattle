# The theory of AnTT, after Sterling's thesis

*Version 4.0. What AnTT's type theory is; where it departs from Jonathan Sterling's thesis; and how the kernel's un-annotated terms are read as terms of that theory. Pointed at from `core.md` and `cubical.md`.*

**The files.** The theory is five files in this folder.

| file | holds |
|---|---|
| `theory.md` (this file) | sections 0 to 13: the framework, the interval and cofibrations, locality, levels, the judgment forms, the Kan operations, the type formers and declarations, how raw terms are read, what that rests on, what is proved and tested, the departures from the thesis |
| `theory-data.md` | sections 14 and 17 to 23: telescopes; the annotated form of a data declaration; its constants, eliminators and Kan operations; how raw data terms are read |
| `theory-universe.md` | sections 15 and 16: `coe` and `hcom` at V types and at composites |
| `theory-index.md` | names for the rules that stand inside a row (J0.1, L2.3, H5.2, …) |

**Where to start.** New here: section 0, then 6, then 12. To check a rule: sections 2 to 8, with 14 before the records' Kan equations. V types and composites: 15.0 first. Data: 17 to 20, and 21 to 23 on need.

**For readers of version 3.4.** Version 3.4 of this file is frozen. That copy is never edited. Version 4.0 is the tree's living text. It is not frozen. **Identifiers are stable:** no row, form or table of version 3.4 has been renamed or renumbered, and none will be. New rows get new letters or the next number. Two changes since 3.4 mend what a row said wrongly: Δ2 (the variable of a `let` is defined, not opaque), and C5 with D13 and P7 (what `∀x` is). A third mends a cross-reference in the sentence after J0's seven rules. Three state what the text lacked and AnTT already does: the constants of an extension type at equal cofibrations are one (P4.q), the constants at equal levels are one (T5.2), and the field names of a record type differ (P3). Two more mend when a data declaration is admitted: a face's term is typed node by node (S8, 17.4), and the stages at which faces are judged hold none of the declaration's Kan equations (18.1). The others add pointers, sentences, and the sections that 3.4 called "owed". Later faults are mended forward, as numbered amendments.

## 0. Before the tables

**What AnTT is.** A predicative Cartesian cubical type theory. Its types are Π, records, extension types (paths and lines among them), V types and formal composites (for univalent universes), a hierarchy of universes, and data types declared by a schema (indexed and higher inductive types included). Every type has coercion and homogeneous composition.

**What this file is.** The theory is given the way the thesis gives its own: as *judgment forms*, *constants* and *equations* over a logical framework. It is not one signature over the thesis's framework. It is schematic in levels and in data declarations, and the framework itself is extended by one principle (X1, section 4). Section 12 lists the differences from the thesis that we know of.

**The source.** Jonathan Sterling, *First Steps in Synthetic Tait Computability: The Objective Metatheory of Cubical Type Theory*, doctoral thesis, Carnegie Mellon University; the copy read is dated 16 October 2021. `(6.4∗3), p. 139` is the thesis's own paragraph number and its printed page (the PDF page is the printed page plus 12). The other abbreviations (ABCFHL, CH, AFH, cooltt, redtt, cctt) are expanded in `docs/sources.md`. "App. B" is Appendix B of Carlo Angiuli's thesis (CMU-CS-19-127). "Angiuli §3.5" and "chapter 4" are in the same thesis. "Sterling–Angiuli" is Sterling and Angiuli, *Normalization for Cubical Type Theory* (LICS 2021; arXiv 2101.11479).

**The programs behind [run].** Where sections 15 to 23 say that a program gave something, the program is not in the tree: 631 small core texts, most of them generated. Fixtures were made of a part of them. They are in the area `theory` of `fixtures/`, which holds fixtures for the rows of all sections, named by the rows they hold: `theory-index.md` has the tables from row to fixture. The older fixtures hold the same rules, mostly at constant dimensions. The other runs cannot be repeated from the tree alone.

**How to read the tables.** Rows are numbered by section: F (framework), I and C (interval, cofibrations), L and X (locality), T (types and levels), J (the judgment forms AnTT uses), H (Kan operations), P (type formers), R (reading raw terms), K (what the reading rests on), D (departures), and Δ (declarations, in section 8). In the two files beside this one: M (telescopes), S, B, BT, N, E, G (data), EQ, HV, HU (V types and composites). In a three-column table the middle column is the thesis, with its declaration as printed, and the right column is AnTT. "As in the thesis" means that the thesis's declaration is AnTT's. `Dn` in the right column points at the departure.

**Which rows are schemas.** Most rows state one constant, with one closed telescope. These state a family of them.
- *Over levels:* every constant that bears a level. `tp`, `tm`, `Type`, Π with `lam` and `app`, `Rec`, `Ext` with `elam` and `eapp`, `V`, `vin`, `vproj`, `box`, `cap`, `coe`, `hcom`. ℓ ranges over the level expressions of section 5, up to their equality: the constants at equal level expressions are one (T5.2).
- *Over a number, or names:* `Rec`, `rec` and the projections (n and the field names); splits, at L2, X1 and J7 (the number of components); `Ext` (the number of dimensions).
- *Over a piece of syntax:* `Ext`, one constant for each closed cofibration expression over its bound dimensions (P4, where P4.q equates the constants at equal cofibrations; P4's two equations and the Kan equations HE are families over the same φ); HU2, one equation for each choice of the composite's ends and faces (16.3).
- *Over a declaration:* Δ1 (one constant and one equation for each definition), Δ7 with C9 and C10 (one constant of 𝔽 and one proof constant for each symbol declaration), Δ6 (one constant for each sealed constant), Δ3, Δ4, and with them every row of sections 17 to 20, Δ3a and Δ4a (20.1 says over what). M6 is over a telescope.

**Words, each in one sense.**

| word | means here |
|---|---|
| **judgment** | the thesis's word for the technical notion: an implementation of `□`, written `J : □` (F1). 𝕀, 𝔽, `[φ]`, `tp_ℓ`, `1`, `𝕀 → 𝔽` and every ∑, ∏ and `=` of judgments are judgments |
| **form** | one of the judgments J1 to J7 of section 6, written `J form`, or `tp_ℓ`, which T4 equates with J1 at `Type ℓ`. These are the judgments at which AnTT has term variables, definitions and terms. (Dimensions, cofibrations and proofs are elements of the judgments 𝕀, 𝔽 and `[φ]`, which are not forms.) The thesis has no word for this narrower class: its "sort" ((6.3∗1), p. 138) and its "form of judgment" ((6.2∗11), p. 138) both mean any `J : □`. (A "sort" in `signatures.md` is one family of a data declaration. `check_sort` in the kernel answers which kind of form a raw term is.) |
| **element** | an element of a judgment. Terms, types, dimensions, cofibrations and proofs are all elements |
| **type** | an element of `tp_ℓ`. Every type has `coe` and `hcom` (T6) |
| **annotated term** | a term of the theory, as a syntax tree in which every constant has all its arguments. The thesis's word ((0.7∗3), p. 33) |
| **raw term** | what the kernel checks (`core.md`'s grammar). It is un-annotated |
| **"Kan"** | the kernel's and the older documents' word for "is `tm(A)` for a type A". It is a legacy word: other forms admit the operations pointwise too |
| **the reference checker**, "both checkers" | not published: a second, slow and plain implementation of AnTT's core theory, written from the documents. "Both checkers" are it and the kernel. Where these pages cite the kernel's files or a run of it, that is the old kernel, which is not published; `judge-rules.md` maps the rules to the main kernel's code |
| **"pretype"** | their word for a form of section 6 that is not `tm(A)` |
| **disjunct** | one conjunction in the disjunctive normal form of a cofibration, taken relative to the context (`cubical.md`, "Entailment and the shape of the context", which says "clause") |
| **conjunctive context** | a context whose cofibration hypotheses amount to one consistent conjunction |
| **visit** | one run of the checker over a raw body, under one disjunct of a hypothesis (R3) |
| **live, dead** | a face, or the text under it, is live on a visit if it is consistent with the context, and dead if not |
| **⊥** | the false cofibration, `0 = 1`. The thesis prints a bent ⊥ for it, on purpose: "it is not the case that ⊥ is the initial object of our syntactic category" ((6.2∗9), p. 137). That is why locality (section 4) is an axiom |
| **ours** | chosen here, not ruled on |

**In four sentences.** Only elements of `tp_ℓ` are types, and each has `coe` and `hcom`. What the older documents call a pretype is a judgment form, and has no level. There are two function spaces, the type former Π and the framework's product ∏, joined by an isomorphism. The kernel writes both as one `(x : A) → B`, and section 9 says how each occurrence is read.

**Status.** Sections 2 to 8, 14 to 20 and 21.3 are definitions. That the rows of 14 to 20 are well formed and cohere is a claim (K7, K8 in 21.2: argued). Sections 9, 10, 21.1 and 21.2 make claims about the kernel, which are argued and tested, not proved. Section 11 sorts them.

## 1. Three layers

| layer | what it is | where specified |
|---|---|---|
| the annotated theory | forms, constants, equations | sections 2 to 8, and 14 to 20 and 21.3 in the two files beside this one |
| the kernel's raw terms | what `antt-terms` checks | `core.md` (grammar); section 9 (how they are read) |
| the surface language | what a person or an agent writes: implicit arguments, pattern clauses, `rw` | `docs/elaborator/` |

The thesis draws the same line, and in the same direction as section 9. Abstract syntax is "the elements of judgments that can be written down" over a signature ((1.3∗1), p. 37). A proof assistant's concrete trees are translated into it by *elaboration*, which "must also fill in bureaucratic details" ((1.3∗2), p. 38). It speaks of an "un-annotated formalism which derives its equational theory directly from the annotated internal language via elaboration" ((0.7∗3), p. 33).

## 2. The framework

| # | the thesis | AnTT |
|---|---|---|
| F1 | There are *signatures* and, among them, *judgments*. `□` is the signature whose implementations are the judgments ((1.2.1∗1), (1.2.1∗6), p. 37). That `□` is not itself a judgment is our inference: nothing there makes it one | as in the thesis. `J : □` is used in the statements of constants. `J form` (section 6) is narrower |
| F2 | `1` is a judgment. `∑_{x:S} T(x)` is a signature, and a judgment when both parts are. `∏_{x:J} T(x)`, for J a judgment, is a signature, and a judgment when T(x) is. `U =_S V` is a signature, and a judgment when S is ((1.2.1∗2) to (1.2.1∗5), p. 37) | as in the thesis, in the statements of constants. **The forms that may be assumed or written in a term are fewer:** those of section 6, which has ∏ but no bare `1`, ∑ or `=` (D3) |
| F3 | `{φ}J`, partial elements: `∏_{z:[φ]} J`, with abstraction and application silent. Defined for a logos at (3.5∗3), (3.5∗4), p. 79; used on judgments from (6.2∗8), p. 137. (That it unfolds so in the framework is our reading. Sterling–Angiuli write `[φ] → J`) | as in the thesis, with abstraction and application written (J5, D21) |
| F4 | `{J ∣ φ ↪ a}`, extents: `∑_{x:J} ∏_{z:[φ]} x =_J a`, with the projection to J silent. Defined for a logos at (3.5∗5), p. 79, after Riehl–Shulman's extension types ((3.5∗6)); used on judgments from (6.3∗1), p. 138. (That it unfolds so in the framework is our reading. Sterling–Angiuli's Fig. 1 defines it so) | at any J (J6; D4) |
| F5 | A judgment has no level. An algebra sends `□` to one universe ((3.7∗2), pp. 82-84), which lies above every `V_α` ((4.5.2∗1-2), pp. 104-105, for Martin-Löf type theory) | as in the thesis |
| F6 | Equality of elements is the framework's `=`. So it is an equivalence and a congruence, and it is stable under substitution, by construction ((1.2.1∗5), p. 37) | as in the thesis |
| F7 | Which judgments may be assumed is a choice: "by carefully choosing which judgments are contexts, we may obtain a decision procedure" ((1.3∗4), p. 38) | J0 says which (D2) |

**Two syntactic classes.** Forms are one class. Elements are the other, and it is a single class: a type is an element (of `tp_ℓ`), and `tm` takes it to a form. A form is an element of no form. The framework's own abstraction and application are written `x ↦ t` and `f(a)` in this file, at every product. A type former's λ and application are constants over them (P1). In the statement of a constant, `J → J′` is the framework's ∏ (F2): `𝕀 → 𝔽`, `tm(A) → tp_ℓ`. Forms are written with `⇒`. The raw `(x : A) → B` is read by R1.

## 3. The interval and the cofibrations

| # | the thesis | AnTT |
|---|---|---|
| I1 | `𝕀 : □`, `0, 1 : 𝕀`. "It is important for our results that the interval is not a type but a judgment" ((6.1∗1), p. 135) | as in the thesis |
| C1 | `𝔽 : □`, `[−] : 𝔽 → □` ((6.2∗1), p. 136) | as in the thesis |
| C2 | `∏_{φ:𝔽} ∏_{p,q:[φ]} p =_{[φ]} q` ((6.2∗1), p. 136) | as in the thesis. The raw language writes every proof `*` |
| C3 | `∏_{φ,ψ:𝔽} ([φ] ≅ [ψ]) → φ =_𝔽 ψ`, "propositional univalence" ((6.2∗1), p. 137) | as in the thesis. So equality of cofibrations is entailment both ways |
| C4 | `(=) : 𝕀 × 𝕀 → 𝔽` with `∏_{r,s:𝕀} (r =_𝕀 s) ≅ [r = s]`, "an equality reflection principle for dimension equality" ((6.2∗4), p. 137) | as in the thesis |
| C5 | `(∀_𝕀) : (𝕀 → 𝔽) → 𝔽` with `(∏_{i:𝕀} [φ(i)]) ≅ [∀_𝕀(φ)]` ((6.2∗5), p. 137) | **not a constant of AnTT's annotated terms,** as no raw term writes it (D13). The one equation that needs it, `coe` at a composite (HU2), uses `∀x.φ` and `∀x.(s = s′)` as an operation on cofibration expressions, defined by recursion in 16.2. Up to C3 it keeps the disjuncts of φ in which x does not occur, an equation `ρ = ρ` never counting as an occurrence. (The kernel's code that runs does not count it either. One function beside it does, and is compiled for tests alone [read] (the kernel's map, at this row)) |
| C6 | `(⊓) : 𝔽 × 𝔽 → 𝔽` with `([φ] × [ψ]) ≅ [φ ⊓ ψ]` ((6.2∗6), p. 137) | as in the thesis, written `∧` |
| C7 | `(⊔) : 𝔽 × 𝔽 → 𝔽` with the two injections `{φ}[φ ⊔ ψ]` and `{ψ}[φ ⊔ ψ]`. It has no elimination constant, because "disjunction is however a kind of colimit, which takes us outside the logical framework" ((6.2∗7), (6.2∗8), p. 137) | as in the thesis, written `∨` |
| C8 | `⊥ := (0 = 1)`, `⊤ := (0 = 0)`, `∂r := (r = 0 ⊔ r = 1)` ((6.2∗9), p. 137; (6.2∗10), p. 138) | `⊥` and `⊤` are raw constants. They are equal to the thesis's by C3 |
| C9 | none: the signature has no constant of 𝔽 but the connectives | **proposition symbols** (D25). For each symbol declaration `p` of the table (Δ7) a constant `Υ_p : 𝔽`, with no equation and no proof constant. So `Υ_p true` is derivable only from hypotheses (J0.1 and the rules after it), and, but for the order of C10, the symbols are independent of one another and of 𝕀. It bears no level. After Gratzer, Sterling, Angiuli, Coquand and Birkedal, "Controlling unfolding in type theory", §3.1: their `p ∈ P`, with P the bounded meet semilattice that the symbols generate under C10's order, which lies in 𝔽 as the closure of the symbols under `∧` and `⊤`. |
| C10 | none | **the order on proposition symbols** (D25). For each symbol declaration `p ≤ ψ` of the table (Δ7) a proof constant `{Υ_p}[ψ]`: whatever makes `Υ_p` true makes ψ true. No symbol gets a proof in the empty context by it, so C9's "only from hypotheses" stands, and no set of symbols becomes inconsistent. The steps generate a partial order, well founded because a bound names only earlier rows of the table. It is the same paper's `prop p ≤ q` |

## 4. Locality: case splits and the empty system

| # | the thesis | AnTT |
|---|---|---|
| L1 | X is *⊥-connected* when `{⊥}X ≅ 1`. "Assuming ⊥, we will write [] for the unique element of X" ((6.2∗11), p. 138) | as in the thesis, with the same notation |
| L2 | X is *𝔽-local* when it is ⊥-connected and, for all φ and ψ, `{φ ⊔ ψ}X` is isomorphic to the matching families `{x₀ : {φ}X, x₁ : {ψ}X ∣ {φ ⊓ ψ} x₀ =_X x₁}`. The element is written `[φ ↪ x₀, ψ ↪ x₁]` ((6.2∗12), p. 138) | as in the thesis, written n-ary: `[φ₁ ↦ t₁ ∣ … ∣ φₙ ↦ tₙ]`, formed where `φ₁ ∨ … ∨ φₙ` holds and `tₖ = tₗ` under `φₖ ∧ φₗ`. The isomorphism gives three equations: the split equals `tₖ` where `φₖ` holds; `t = [φ₁ ↦ t ∣ … ∣ φₙ ↦ t]` (η); and two splits are equal when they are equal under each `φₖ` |
| L3 | `isLocal : □ → □` ((6.2∗13), p. 138; its body is not printed) | as in the thesis |
| L4 | `isLocal(𝕀)`, `isLocal(𝔽)`, `∏_{φ:𝔽} isLocal([φ])` ((6.2∗14), p. 138) | true of the judgments, but **AnTT's annotated terms have no split of dimensions, cofibrations or proofs**, as its raw language means to have none (D3; 9.4, the second difference). Nothing is lost: by η, a term that contains a split of dimensions equals a split of terms, each with an ordinary dimension in that place |
| L5 | `isLocal(tp_α)`, `∏_{A:tp} isLocal(tm(A))` ((6.4∗1), p. 139) | as in the thesis. So a split of types is an element of one `tp_ℓ`: all its components are at that ℓ |
| L6 | nothing is said of compound judgments | every form of section 6 is local (X1-elem, below) |

**X1. A form may be given by cases. (Not in the thesis: D1.)** The thesis cannot state it: `isLocal` takes a judgment, and `□` is not one (F1). It is an extension of the framework, with these rules.

```
Γ ⊢ φ₁ ∨ … ∨ φₙ true     Γ, [φₖ] ⊢ Jₖ form  (each k)     Γ, [φₖ ∧ φₗ] ⊢ Jₖ = Jₗ form  (each k, l)
──────────────────────────────────────────────────────────────────────────────────────────  X1-form   (n ≥ 0)
Γ ⊢ [φ₁ ↦ J₁ ∣ … ∣ φₙ ↦ Jₙ] form

Γ ⊢ φₖ true  gives  Γ ⊢ [φ₁ ↦ J₁ ∣ …] = Jₖ form                                                X1-face
Γ ⊢ φ₁ ∨ … ∨ φₙ true  and  Γ ⊢ J form  give  Γ ⊢ J = [φ₁ ↦ J ∣ … ∣ φₙ ↦ J] form                 X1-η
Γ ⊢ φ₁ ∨ … ∨ φₙ true  and  Γ, [φₖ] ⊢ J = J′ form  (each k)  give  Γ ⊢ J = J′ form               X1-ext

Γ ⊢ φ₁ ∨ … ∨ φₙ true     Γ ⊢ J form     Γ, [φₖ] ⊢ tₖ : J  (each k)     Γ, [φₖ ∧ φₗ] ⊢ tₖ = tₗ : J  (each k, l)
──────────────────────────────────────────────────────────────────────────────────────────  X1-elem   (n ≥ 0)
Γ ⊢ [φ₁ ↦ t₁ ∣ … ∣ φₙ ↦ tₙ] : J          with L2's three equations
```

- `J form` here means J1 to J7. X1 does not split 𝕀, 𝔽 or `[φ]` against anything, and says nothing of `1`, ∑ or `=`.
- With n = 0 the premise is `Γ ⊢ ⊥ true`. Then `[]` is a form, and by X1-ext any two forms are equal.
- X1-elem says that every form is local. At `tm(A)` it is L5. At products and the extent it follows from L5 pointwise. At a split form it is an axiom: it cannot be glued from locality of the components.
- `J = J′ form` is equality of forms (J8). It is a judgment of the framework's own and not a form, so it cannot be assumed.
- *What supports it.*
  - cooltt's core has it: `TpCofSplit`, `tp_abort` (core/SyntaxData.ml:73, Syntax.ml:17), and `equate_tp` opens with `abort_if_inconsistent` (core/Conversion.ml:80-81).
  - In a topos where `φ ∨ ψ` is the union of subobjects and ⊥ is the empty one, every object is local, the universe that interprets `□` included. That last sentence is argued, not checked against the thesis's models.

**The theory has no primitive rule "to judge something under φ ∨ ψ, judge it under φ and again under ψ".** That principle is derived: from L2 for elements and their equations, and from X1 for forms. The kernel applies it wholesale (R3).

## 5. Types, levels, universes

| # | the thesis | AnTT |
|---|---|---|
| T1 | forms `tp_α` and `tm_α(A)` for each level α (Fig. 1.2, p. 47) | `tp_ℓ`, and `tm_ℓ(A)` for `A : tp_ℓ`. This file writes `tm(A)` |
| T2 | α ranges over `ℕ ∪ {⋄}`. `tp` is `tp_⋄`, a top level with no universe (Fig. 1.2, p. 47) | no ⋄ (D5). "A is a type" means `A : tp_ℓ` for some ℓ. In a consistent context that ℓ is unique (a claim about raw terms: K1). Under ⊥ it is not: all forms are equal there |
| T3 | lifts `⟨↑^β_α⟩ : tp_α → tp_β` for α ≤ β: functorial, injective, with `tm_α(A) =_□ tm(⟨↑^⋄_α⟩A)`, and commuting with Π, Σ, the circle, path and glue (Fig. 1.2, p. 47; (6.4∗6), (6.4∗7), p. 140; (6.4∗11), p. 141) | no lifts (D5). A type is placed higher by a declared record such as `Lift` (`core.md`, "Universes"): a new type, with a bijection on elements |
| T4 | `U_n : tp_{n+1}` with `tm_{n+1}(U_n) =_□ tp_n`, an equality of judgments (Fig. 1.2, p. 47, which prints m for n twice) | as in the thesis: `Type ℓ : tp_{ℓ+1}` and `tm(Type ℓ) = tp_ℓ form`. So an element of `Type ℓ` is a type, and nothing is written to decode it |
| T5 | levels are external numerals. There is no judgment of levels (Fig. 1.2's caption) | level expressions (below), with prenex level parameters on declarations (D6) |
| T6 | every `A : tp` has `coe` and `hcom` ((6.4∗3), p. 139) | as in the thesis, at each `tp_ℓ` |

**Levels.** `ℓ ::= n ∣ u + n ∣ ℓ ⊔ ℓ`, where u is a level parameter of the enclosing declaration. (This file keeps α for the thesis's level index and for cofibration variables.)
- Two expressions are equal when they agree under every assignment of natural numbers to the parameters. The max-plus normal form `max(n, u₁ + n₁, …)`, kept *saturated* (the constant is at least every parameter's offset), decides this (`core.md`, "Universes"). So `1 ⊔ (u + 1) = u + 1`. **Whatever bears a level bears it up to this equality:** if `ℓ = ℓ′` then `tp_ℓ` is `tp_ℓ′`, and each constant at ℓ is that at ℓ′. It has to be said, because a level is an index, in no context, and equals for equals (J9) reaches only arguments.
- `ℓ + 1` adds one to every summand.
- `ℓ ≤ ℓ′` means `ℓ ⊔ ℓ′ = ℓ′`.
- Substitution: `(u + n)[ℓ/u] = ℓ + n`, and it goes through `⊔`.
- A level parameter is in no context. The parameters ū of one declaration are pairwise distinct names. (AnTT's text front end and the reference both refuse a repeated one, `t {u u} : …`, as `Parse` [run; `fixtures/reject/core/ALevelParameterDeclaredTwice`, `fixtures/reject/signatures/ADataTypesLevelParameterDeclaredTwice`]. `signatures.md`, "Record declarations", had it in a parenthesis: "a level parameter declared twice is refused by the two front ends … and not by the kernel". The kernel does not compare the names: in an item a parameter is a number below the arity, with the names kept beside (`export-format.md`), so a repeated name confuses the text alone [read].) **A declaration with parameters ū is admitted symbolically:** its judgments are derived with ū as symbols, under the equality above. That is what the kernel does, and what a formalization should take. Each instance, at closed levels or at level expressions of another declaration, is then derivable by substitution [argued].
- The implementation writes numerals up to 2²⁴ only: `Type 2²⁴` is accepted and its own level cannot be written. That is a limit of the kernel, not a top level of the theory. **The bound reaches a level that no text writes** [run on both checkers]: AnTT applies it also to the universe of the type that a `box` or a `cap` carries, a level that AnTT works out and the text does not write. So `cap 0 1 (Type 2²⁴) [] (box 0 1 (Type 2²⁴) [] A)` is refused as `LevelTooLarge`, though it writes no larger numeral; with 5 for 2²⁴ the same text is accepted. The reference accepts both. The same holds of any `box` or `cap` whose carried type's universe passes 2²⁴, which level arithmetic through definitions can reach [argued]. No other such place is known: it is the one at which the checker types a level that it wrote itself [read]. This too is a limit of the kernel and no rule of the theory. Nothing unsound follows. To lift it is estimated at 8 to 15 lines of the kernel; that has not been done.

## 6. The judgment forms AnTT uses

This section is the dictionary for "pretype". Contexts, forms and elements are given by rules. Γ ranges over contexts.

**J0. Contexts.** `Γ ::= · ∣ Γ, x : J ∣ Γ, i : 𝕀 ∣ Γ, α : 𝔽 ∣ Γ, [φ]`, where `Γ ⊢ J form` and `Γ ⊢ φ : 𝔽`.
- **Proofs are written `*`,** in annotated terms as in raw ones: `Γ ⊢ * : [φ]` exactly when `Γ ⊢ φ true`. By C2 nothing is lost, and a hypothesis needs no name. This file writes `Γ, [φ]`.
- `Γ ⊢ φ true` is generated by these rules:
  - a hypothesis `[φ]` in Γ;
  - `r = r`, and `⊤`;
  - if φ is true and `φ = ψ : 𝔽`, then ψ is true;
  - from `r = s` true, r and s are equal dimensions, and conversely (C4);
  - `φ ∧ ψ` exactly when both (C6);
  - `φ ∨ ψ` from either (C7);
  - from `φ ∨ ψ` true, χ true under `[φ]` and χ true under `[ψ]`, χ is true; and from ⊥, anything (L4, locality of `[χ]`).

  It is mutual with equality of dimensions (the fourth rule) and with equality of cofibrations (the third rule, and C3). `⊤` and `⊥` are constants of AnTT's annotated terms, equal to `0 = 0` and `0 = 1` (C8). `cubical.md`, "The interval and the cofibration language", decides it.
- Which forms may be assumed is wider than in the thesis's theorems (D2).

**Forms.**

| # | form | formed when | raw | elements and equations |
|---|---|---|---|---|
| J1 | `tm_ℓ(A)` | `Γ ⊢ A : tp_ℓ` | `A` | by the type's own constants (section 8) |
| J2 | `(x : J) ⇒ J′` | `Γ ⊢ J form`, `Γ, x : J ⊢ J′ form` | `(x : K) → K′` | `x ↦ t`, `f(a)`; β, η |
| J3 | `(i : 𝕀) ⇒ J` | `Γ, i : 𝕀 ⊢ J form` | `(i : 𝕀) → K` | `i ↦ t`, `f(r)`; β, η |
| J4 | `(α : 𝔽) ⇒ J` | `Γ, α : 𝔽 ⊢ J form` | `(α : 𝔽) → K` | `α ↦ t`, `f(φ)`; β, η |
| J5 | `{φ}J` | `Γ ⊢ φ : 𝔽`, `Γ, [φ] ⊢ J form` | `[φ] → K` | `[φ] ↦ t`, and `f(*)` where φ is true; β, η |
| J6 | `{J ∣ φ ↪ a}` | `Γ ⊢ J form`, `Γ ⊢ φ : 𝔽`, `Γ ⊢ a : {φ}J` | `K [φ ↦ a]` | `in_s(t)` for `t : J` with `Γ, [φ] ⊢ t = a(*)`; `out_s(u) : J`. `out_s(in_s(t)) = t`; `in_s(out_s(u)) = u`; `Γ, [φ] ⊢ out_s(u) = a(*)`. (D4) |
| J7 | `[φ₁ ↦ J₁ ∣ … ∣ φₙ ↦ Jₙ]` | X1-form | `[φ₁ ↦ K₁ ∣ …]` | X1 |

- J2 to J5 are the framework's ∏ (F2) at its four kinds of domain. This file calls them **the four products**.
- **Parameters.** In an annotated term the abstraction and the application of a product carry its domain and codomain, a split carries its form, and `in_s` and `out_s` carry J, φ and a (D4). The raw term keeps only the φ of `λ [φ].`. The rest are recovered by R4. *(The φ and a of `out_s` are among the rest.)*
- **Presuppositions.** `Γ ⊢ t : J` presupposes `Γ ⊢ J form`. `Γ ⊢ J form` presupposes that Γ is a context. `Γ ⊢ r : 𝕀` and `Γ ⊢ φ : 𝔽` presuppose the same. `Γ ⊢ φ true` presupposes `Γ ⊢ φ : 𝔽`. An equation presupposes both of its sides. A rule may be used only where what its conclusion presupposes holds. In a family of derivations over raw syntax that is one more PREMISE wherever the conclusion names something that no premise names: of J0's rules, at J0.2a (`r : 𝕀`), J0.6a and J0.6b (the other disjunct is a cofibration) and J0.7b (`χ : 𝔽`).
- 𝕀, 𝔽 and `[φ]` are judgments but not forms. They stand only as the domain of a product or in a context, and nothing maps into them (D3). (cooltt says the same of its `Dim`, `Cof`, `Prf`: 'A "virtual type" is one that is only permitted to appear as the domain of a pi type', core/Tactic.mli:23.) `tp_ℓ` is a primitive judgment (T1), and `tp_ℓ form` is a formation rule of its own, with no premise (T1.f in the index). T4 then equates it with J1 at `Type ℓ`, that is, with `tm_{ℓ+1}(Type ℓ)`.
- `(x : tm(A)) ⇒ tm(B)` IS a form: P1 needs it to state its isomorphism. No raw term is ever read as it standing alone (R1).
- **The dictionary.**
  - "K is Kan" means that K is read as J1.
  - "K is a pretype" means that K is read as one of J2 to J7.
  - "K is a type or a pretype" means either.
  - "Binder sort" means 𝕀, 𝔽 or `[φ]`.
- A form has no level, and no variable ranges over forms.

**J8. Equality of forms,** `Γ ⊢ J = J′ form`, is the least relation closed under these rules:
- (a) reflexivity, symmetry, transitivity;
- (b) `tm_ℓ(A) = tm_ℓ(B)` when `A = B : tp_ℓ`;
- (c) a congruence for each of J2 to J5 and J7, the parts being compared under the binder or the face, and `{φ}J = {ψ}J′` asking `φ = ψ : 𝔽`;
- (d) `{J ∣ φ ↪ a} = {J′ ∣ ψ ↪ b}` when `J = J′`, `φ = ψ` and `a = b`;
- (e) T4;
- (f) X1-face, X1-η, X1-ext.

An element of J is an element of J′ when `J = J′`. **It is not asserted that `tm` is injective,** nor any other former.

**J9. The kinds of judgment, variables, substitution.** 𝒥 ranges over `J form`, `J = J′ form`, `t : J`, `t = t′ : J`, `r : 𝕀`, `r = s : 𝕀`, `φ : 𝔽`, `φ = ψ : 𝔽` and `φ true`, and over "Γ is a context", so that substitution in the middle of a context also concludes that `Γ, Γ′[a/x]` is one. A variable has what the context gives it: `Γ, x : J, Γ′ ⊢ x : J`, and likewise for `i : 𝕀` and `α : 𝔽`. Substitution and equals for equals are the framework's (F6). If `Γ, x : J, Γ′ ⊢ 𝒥` and `Γ ⊢ a : J` then `Γ, Γ′[a/x] ⊢ 𝒥[a/x]`, and likewise for `i : 𝕀` and `α : 𝔽`. A hypothesis `[φ]` is discharged when φ is true. If moreover `a = a′ : J`, the two instances are equal, over `Γ, Γ′[a/x]`. (That context and `Γ, Γ′[a′/x]` are equal entry by entry, and a judgment passes from the one to the other by J8's conversion, weakening by a variable and substitution [argued, by induction on Γ′]. So the side does not matter, and no judgment "two contexts are equal" is needed.) Equals for equals holds likewise at `i : 𝕀`, for `r = s : 𝕀`, and at `α : 𝔽`, for `φ = ψ : 𝔽`: dimensions and cofibrations are elements (section 0), and F6 speaks of every element. (There the two contexts may differ at a hypothesis `[χ]` too. The two instances of χ are equal cofibrations, so each is true under the other (J0.1, J0.3), and a judgment passes by adding the one hypothesis (J9.w) and discharging the other (J9.s4) [argued].) H2's own extent leans on it at 𝕀: `a : A(r)` stands at `A(s)` under `r = s` (C4). What it does not reach is an index, for which no variable stands: a level (T5.2), the φ of `Ext` (P4.q). Adding a hypothesis `[φ]`, for `Γ ⊢ φ : 𝔽` (restriction), is weakening. Weakening by a variable is the framework's too: if `Γ, Γ′ ⊢ 𝒥` and `Γ ⊢ J form` then `Γ, x : J, Γ′ ⊢ 𝒥`, and likewise for `i : 𝕀` and `α : 𝔽`.

## 7. The Kan operations

| # | the thesis | AnTT |
|---|---|---|
| H1 | `HCom(A) = ∏_{r,s:𝕀} ∏_{φ:𝔽} ∏_{a : ∏_{i:𝕀} {i = r ⊔ φ}A} {A ∣ r = s ⊔ φ ↪ a(s)}`, for A a judgment ((6.3∗1), p. 138) | as in the thesis. The raw `hcom r s A ⟨φ₁ ↦ j.t₁ ∣ …⟩ t` gives `φ = φ₁ ∨ … ∨ φₙ` and `a(i) = [i = r ↦ t ∣ φ₁ ↦ t₁[i/j] ∣ …]`. That this is a matching family is the rule's premises: `tₖ[r/j] = t` under `φₖ`, and `tₖ = tₗ` under `φₖ ∧ φₗ` (D20) |
| H2 | `Coe(A) = ∏_{r,s:𝕀} ∏_{a:A(r)} {A(s) ∣ r = s ↪ a}`, for A a line of judgments ((6.3∗2), p. 138) | as in the thesis |
| H3 | `Com(A)`, and `mk-com(c, h)^{r⇝s;φ} a = h_s^{r⇝s;φ} (λi. c^{i⇝s} a(i))` ((6.3∗3), (6.3∗4), pp. 138-139) | as in the thesis: `com` is defined so. It is not a raw term. The elaborator lowers the written form, so the kernel checks the lowered premise only, which is weaker than ABCFHL §2.7's for a primitive `com` |
| H4 | `coe : ∏_{A:𝕀→tp} Coe(A)`, `hcom : ∏_{A:tp} HCom(A)`, at `tp = tp_⋄` ((6.4∗3), p. 139) | `coe_ℓ : ∏_{A:𝕀→tp_ℓ} Coe(i ↦ tm_ℓ(A i))` and `hcom_ℓ : ∏_{A:tp_ℓ} HCom(tm_ℓ(A))`, at each ℓ (D5) |
| H5 | the results lie in extents, whose projection is silent (F4) | the raw `coe …` and `hcom …` are read as `out_s` of the constant's result (R5). So `coe r r (i.A) t = t`, `hcom r r … = t`, and `hcom` equals its tube where a face holds |
| H6 | φ ranges over all of 𝔽: there is no validity condition ((6.3∗1)) | as in the thesis |

## 8. The type formers, and the declarations

Each former is a constant into some `tp_ℓ`, together with an isomorphism between `tm` of it and a judgment of the framework. The isomorphism's two directions are the introduction and the elimination, and its two round trips are β and η. **They are isomorphisms, not equations, at every former.** The "parameters" column lists every argument of the annotated constants. **Bold** marks the ones that the raw form keeps.

| # | former | the thesis | AnTT: constant and isomorphism | parameters (bold: kept in the raw form) | `coe`, `hcom` |
|---|---|---|---|---|---|
| P1 | Π | `Π : tp` over a family, `λ : (∏_{x:tm(base)} tm(fib(x))) ≅ tm(Π)` (Fig. 1.1, p. 46). `Π_n : fam(tp_n, tm_n) → tp_n`: both sides at one level (Fig. 1.2, p. 47) | `Π_{ℓ₁,ℓ₂}(A, B) : tp_{ℓ₁⊔ℓ₂}` for `A : tp_{ℓ₁}`, `B : tm(A) → tp_{ℓ₂}`. `lam : ((x : tm A) ⇒ tm(B x)) ≅ tm(Π(A, B))`, with inverse `app` (D5) | former: ℓ₁, ℓ₂, **A**, **B**. `lam`: ℓ₁, ℓ₂, A, B, **the function**. `app`: ℓ₁, ℓ₂, A, B, **f** (then the framework's application to **a**) | (6.4∗4), p. 139 (its `coe` rule drops an `f(…)` in print); `cubical.md`, "The Kan operations" |
| P2 | line | `∏_{i:𝕀} A(i)` is the framework's product ((6.1∗4), p. 136). No constant of the signature makes a type of it | as in the thesis: `(i : 𝕀) → A` is the form J3. The type of lines is P4 with no faces, `Ext (i). A []`. (D8) | | none |
| P3 | records | binary Σ, `pair : (∑_{x:tm(base)} tm(fib(x))) ≅ tm(Σ)` (Fig. 1.1, p. 46) | `Rec_{ℓ̄}(f₁ : A₁, …, fₙ : Aₙ) : tp_{ℓ₁⊔…⊔ℓₙ}` (`tp_0` when n = 0), each `Aₖ` over the earlier fields, the names `f₁, …, fₙ` pairwise distinct. (That is a condition on which constants there are, not a discipline on raw terms: a projection takes the NAME, so at `Rec(a : A, a : A)` the first equation below would give `rec(x, y).a = x` and `= y`.) As arguments of the constant the `Aₖ` are framework families, curried: `A₁ : tp_{ℓ₁}`, `A₂ : (x₁ : tm A₁) ⇒ tp_{ℓ₂}`, `A₃ : (x₁ : tm A₁) ⇒ (x₂ : tm(A₂(x₁))) ⇒ tp_{ℓ₃}`, and so on (J2 iterated, as P1's B is; M3). Below, `tm(Aₙ)` in the ∑ is `tm(Aₙ(x₁)…(x_{n−1}))`, and `Aₖ[t̄_{<k}]` is the family at `t₁, …, t_{k−1}`. The `Aₖ` are not functions from the ∑ of the earlier fields: no variable ranges over a ∑ (D3). `rec` and the projections take the same n families. `Rec(Θ)`, for a telescope Θ (M1), is `Rec` at the families `x̄_{<k} ↦ Aₖ`. `rec : (∑_{x₁:tm A₁} … tm(Aₙ)) ≅ tm(Rec(…))`, the left side being the framework's iterated ∑ (`1` when n = 0). `rec` takes n elements, `tₖ : tm(Aₖ[t̄_{<k}])`, and there are n projections. The equations are `rec(t̄).fₖ = tₖ` and `t = rec(t.f₁, …, t.fₙ)`. The ∑ is only how the isomorphism is stated: an annotated term never holds an element of a ∑ or of `1` (D3). The field names and their order are part of the former. A declared record `R{ℓ̄} p̄` is a constant with the same isomorphism and its own identity (D10) | former: ℓ̄, **names**, **Aₖ**. `rec`: the telescope, **names**, **tₖ**. Projection: the telescope, **t**, **f** | (6.4∗4) for Σ. Componentwise, every later field by `com` (`cubical.md`; `kan-data.md`) |
| P4 | extension types | `path_α : (∑_{A:𝕀→tp_α} ∏_{i:𝕀} {∂i}A(i)) → tp_α`, `(∏_{i:𝕀} {A(i) ∣ ∂i ↪ a}) ≅ path(A, a)` ((6.4∗7), p. 140) | `Ext^n_ℓ(A; φ ↦ u) : tp_ℓ`, n ≥ 1, for `A : 𝕀ⁿ → tp_ℓ`, `φ : 𝕀ⁿ → 𝔽` built from the n bound dimensions alone, and `u(ī) : {φ(ī)}tm(A ī)`. `elam : ((ī : 𝕀ⁿ) ⇒ {tm(A ī) ∣ φ(ī) ↪ u(ī)}) ≅ tm(Ext(…))`, with inverse `eapp`. `(ī : 𝕀ⁿ) ⇒` is J3 iterated n times. "Built from the bound dimensions alone" is a condition on syntax, so `Ext` is a family of constants, one for each closed cofibration expression φ over ī. **The family respects equality of cofibrations (P4.q):** if `ī : 𝕀ⁿ ⊢ φ = ψ : 𝔽` then the constants `Ext`, `elam` and `eapp` at φ are those at ψ. It has to be said, because φ is an index and equals for equals (J9) reaches only arguments. Fully applied, it is three equations: `Ext_φ(A; u) = Ext_ψ(A; u) : tp_ℓ`, `elam_φ(f) = elam_ψ(f) : tm(Ext(A; φ ↦ u))` and `eapp_φ(e) = eapp_ψ(e) : (ī : 𝕀ⁿ) ⇒ {tm(A ī) ∣ φ(ī) ↪ u(ī)}`. (The forms of the constants at φ and at ψ are equal by J8's congruences.) With F6 in A and u it gives `Ext(A; φ ↦ u) = Ext(A′; ψ ↦ u′) : tp_ℓ` when `A = A′` over `Γ, ī`, `φ = ψ` over ī alone, and `u(ī)(*) = u′(ī)(*) : tm(A ī)` over `Γ, ī, [φ]`. The raw former's several faces `φₕ ↦ uₕ` give `φ = φ₁ ∨ … ∨ φₖ` and `u = [φₕ ↦ uₕ]`, with the premise `uₕ = uₗ` under `φₕ ∧ φₗ`. `PathP (i.A) a₀ a₁` is n = 1, `φ = ∂i` (D9) | former: ℓ, **n**, **A**, **φ**, **u**. `elam`: ℓ, n, A, φ, u, **the function** (the raw `⟨ī⟩` layers give n back). `eapp`: ℓ, n, A, φ, u, **e**, **r̄** (the length of r̄ gives n back; φ and u are not kept) | (6.4∗7) for path (its `hcom` rule is misprinted); `extension-types.md` §4 |
| P5 | universes | T4. §6.4 prints no `coe` at `U_n`; the model has the identity ((7.3.5∗2), p. 162) | T4. `coe` at `Type ℓ` is the identity | **ℓ** | P7 |
| P6 | V | `glue_α : ∏_{D:Desc_α} {tp_α ∣ D.φ ↪ D.A}`, with an isomorphism from pairs, named `englue` and `unglue` ((6.4∗9) to (6.4∗12), pp. 140-141). For its Kan operations "we refer the reader to their definition by" ABCFHL ((6.4∗13)) | `V_ℓ(r, A, B, e) : {tp_ℓ ∣ r = 0 ↪ A, r = 1 ↪ B}` for `B : tp_ℓ`, `A : {r = 0}tp_ℓ`, `e : {r = 0}tm(Equiv A B)`. `vin(u, v) : {tm(V) ∣ r = 0 ↪ u, r = 1 ↪ v}` for `u : {r = 0}tm A` and `v : {tm B ∣ r = 0 ↪ e.0(u)}`. `vproj(t) : {tm B ∣ r = 0 ↪ e.0(t), r = 1 ↪ t}`. `vproj(vin(u, v)) = v`; `t = vin(t, vproj(t))` (`universe.md`, "V types") (D11) | all of ℓ, **r**, **A**, **B**, **e** at the former, at `vin` (with **u**, **v**) and at `vproj` (with **t**). Only ℓ is dropped | HV1 to HV3 (section 15) |
| P7 | composites | `hcom` at `U_n` is DEFINED as a glue type ((6.4∗14), p. 141) | `F := hcom_{ℓ+1}(r, s, Type ℓ; φ ↦ i.B; A) : {tp_ℓ ∣ r = s ↪ A, φ ↪ B(s)}` does not reduce: it is a type former. `box(u, u₀) : {tm F ∣ r = s ↪ u₀, φ ↪ u}` for `u : {φ}tm(B s)` and `u₀ : {tm A ∣ φ ↪ coe^{s⇝r}_{i.B} u}`. `cap(t) : {tm A ∣ r = s ↪ t, φ ↪ coe^{s⇝r}_{i.B} t}`. `cap(box(u, u₀)) = u₀`; `t = box(t, cap(t))` (`universe.md`, "Formal composite types") (D11) | **ℓ**, **r**, **s**, **A**, **the tubes** at the former. At `box` and `cap` the same but for ℓ, which is dropped | HU1, HU2 (section 16). `coe` uses `∀x` (C5, 16.2) |
| P8 | data | weak booleans (Fig. 1.1, p. 46; (6.4∗5), pp. 139-140) and the circle, "a single higher inductive type" ((6.4∗6), p. 140) | a schema of declarations (Δ3 below; sections 17 to 21) (D12, D14) | N1 to N7 (section 18) | G1 to G8 (section 20) |

*P6 and P7 are written in shorthand.* 15.0 spells it out. The two sides of their β and η lie in different extents, and the equations are between the `out_s`. A, e, u and B are partial elements written as if total. v and u₀ are elements of extents, used as `out_s(v)` and `out_s(u₀)`: at the faces `r = 1 ↪ v` and `r = s ↪ u₀`, and on the right of the two β. An extent with two faces abbreviates one face and a split. One with one face is J6's own form, with no split. P7's premise `B(r)(*) = A` under φ is H1's matching condition. F's extent is H1's, spelled with two faces.

*Not in AnTT:* the extensional equality type `eq` of `ML_ext` (Fig. 1.2). The cubical theory does not include it either ((6.4∗1), p. 139, includes `ML_base`).

**The Kan equations at Π, records, extension types and universes.** `f(a)` abbreviates `app(f)(a)`, and `e @ ī` abbreviates `out_s(eapp(e)(ī))`. The results are taken through `out_s` (H5).

```
Π       coe^{r⇝s}_{z.Π(A,B)} f            = lam(x′ ↦ coe^{r⇝s}_{z. B(z, coe^{s⇝z}_{z.A} x′)} (f(coe^{s⇝r}_{z.A} x′)))
        hcom^{r⇝s}_{Π(A,B)} ⟨φ ↦ z.t⟩ f   = lam(x ↦ hcom^{r⇝s}_{B(x)} ⟨φ ↦ z. t(x)⟩ (f(x)))
records coe^{r⇝s}_{z.Rec(Θ)} t               = rec(mcoe^{r⇝s}_{z.Θ}(t.f̄))                                       each field along its type at the earlier fields' fillers (M4, M6)
        hcom^{r⇝s}_{Rec(Θ)} ⟨φ ↦ z.t⟩ b        = rec(fill^{r⇝s}_{Θ;(hcom,com,…,com)}(φ; (z ↦ [φ] ↦ t.f̄); b.f̄))   the first field by hcom, every later one by com (M5, M6)
Ext     coe^{r⇝s}_{z.Ext(A; φ ↦ u)} e          = elam(ī ↦ in_s(com^{r⇝s}_{z.A ī} ⟨φ ↦ z.u⟩ (e @ ī)))    where φ is not false for fresh ī
                                               = elam(ī ↦ in_s(coe^{r⇝s}_{z.A ī} (e @ ī)))                where it is
        hcom^{r⇝s}_{Ext(A; φ ↦ u)} ⟨ψ ↦ z.t⟩ e = elam(ī ↦ in_s(hcom^{r⇝s}_{A ī} ⟨φ ↦ _.u ∣ ψ ↦ z. t @ ī⟩ (e @ ī)))
Type ℓ  coe^{r⇝s}_{z.Type ℓ} A = A;    hcom at Type ℓ is P7's former
```

The first two are (6.4∗4) as meant: the thesis's print drops `f(…)` in the first. The `Ext` rules at n = 1 and `φ = ∂i` are (6.4∗7) as meant.

**At P6 and P7 the raw terms carry everything but levels.** At P8 it is otherwise: a point constructor drops its parameters too (R4), and the formers, path constructors and eliminators KEEP their level arguments. The rules of all three, in this file's own terms, are in the two files beside it. `coe` and `hcom` at V types and at composites: sections 15 and 16 (`theory-universe.md`). Telescopes, the annotated form of a declaration, constructors with boundaries, eliminators, `hcom` under constructors and indexed families: sections 14 and 17 to 21 (`theory-data.md`). `universe.md`, `signatures.md`, `eliminators.md`, `hits.md`, `indexed-families.md` and `kan-data.md` state the same rules on raw terms, with the reasons for them.

**Declarations.** (Δ3 and Δ4 are dense. Δ3a and Δ4a, in 21.3, say the same in full and are easier to read first.) The theory is relative to a *table* of declarations, each admitted over the earlier ones (`interface.md`). The kernel can also take the LAST declarations of the table away again, all those admitted since a point that the caller marked beforehand (`Globals::end_group`). That needs no rule: each declaration's premises speak of the earlier ones alone, so a table cut off at any point is a table. The kernel can also check a definition's body later than its statement, while other bodies are checked against the statement alone (`Globals::promise`). The table is then what has been installed, in the order of installation. That needs no rule either, by two facts [argued]: a derivation that never unfolds `d` stays one when `d` gets its equation, and a derivation holds over any table that has the entries it names.

| # | declaration | admitted when | adds |
|---|---|---|---|
| Δ1 | definition `d {ū} : J := t` | `· ⊢ J form` and `· ⊢ t : J`, with ū as symbols | a constant `d{ℓ̄} : J[ℓ̄]` with `d{ℓ̄} = t[ℓ̄]` (δ). J may be any form (J1 to J7). The body is an element: no definition's body is a form |
| Δ2 | `let x : J = t in u`; `the J t` | these are syntax of annotated terms, not declarations. From `t : J` and `u[t/x] : J″`, `let x : J = t in u : J″`. So the body is typed with x DEFINED as t, not opaque, as the kernel types it. What is still asked of u itself: x is a term variable (J0's entry `x : J`), and stands in u only where a term stands, not where a dimension, a cofibration or a proof does. `[t/x]` is the operation on syntax that J9 writes so. (The condition follows from the premise wherever x occurs, since the only elements of 𝕀 are 0, 1 and the variables `i : 𝕀`, and likewise for 𝔽 and `[φ]` [argued]. It is said for a reading with one space of variables.) 𝕀, 𝔽 and `[φ]` are not forms (section 0, "form"), so no `let` binds a dimension. (The opaque rule is a special case: if `x : J ⊢ u : J′` then `u[t/x] : J′[t/x]`, by J9.) From `t : J`, `the J t : J`. J is any form | the equations `let x : J = t in u = u[t/x]` and `the J t = t`. A `let` may also stand where a form stands: from `t : J` and `J′[t/x] form`, `let x : J = t in J′` is a form, equal to `J′[t/x]`, with the same asked of x in J′ |
| Δ3 | data `X {ū} (p̄ : Γ_P) : (ē : Δ) → Type ℓ`, with several families, constructors and path constructors | S1 to S10 (section 17; on raw terms, `signatures.md` R1 to R6). Every parameter, index, field and infinitary domain is a type, so every function space in the derived types below is Π, except over a dimension. The level of every index, field and infinitary domain is ≤ ℓ (D7) | `X{ℓ̄} : tm(Π …(Type ℓ))`. Point constructors `c`, with parameters ℓ̄ and p̄ and **the fields**, always fully applied. Path constructors `c{ℓ̄} : (p̄ : Γ_P) ⇒ (x̄ : fields) ⇒ (ī : 𝕀) ⇒ tm(X p̄ ē)`: constants at a FORM, with the equations `c(p̄, x̄, r̄) = mₖ` where `φₖ[r̄]` holds, and with **ℓ̄**, **p̄**, **x̄** and **r̄** kept. (The thesis puts the boundary in the sort, `loop : ∏_{i:𝕀} {S¹ ∣ ∂i ↪ base}`, with a silent projection. The content is the same: D21.) Eliminators `elim_X{ℓ̄, κ}`: constants at a TYPE, an iterated Π, where κ is the motives' level (D16). A partly applied head of either is an ordinary application (J2, J3, P1). The ι-equations and Kan operations. In full: N1 to N7, E1 to E4, G1 to G8 (Δ3a, 21.3) |
| Δ4 | record `R {ū} (p̄ : Γ_P) : Type ℓ` | `signatures.md`, "Record declarations". Every parameter and field is a type. The level of every field is ≤ ℓ (D7) | P3. In full: Δ4a (21.3) |
| Δ5 | outside the theory: an assumed definition (a constant with no equation, that is, an axiom; both languages can declare one, the core format as `axiom f {ū} : J`, `interface.md`); admission on trust (also of a definition by its form alone, whose body comes later, once and on trust); a native extension's literals (abbreviations of closed constructor terms) and operations (equations taken on trust: the answer is not compared with the checked body; an operation bound to a sealed constant of Δ6 has these equations at literals also where ψ is not true, and there they stand for no derivation of the theory: `sealed.md`, "A sealed native operation") | each an explicit opt-in | `trust_report` names what came in so (D19) |
| Δ6 | sealed constant `f {ū} : {J ∣ ψ ↪ a}` (D25; at any form J) | `· ⊢ {J ∣ ψ ↪ a} form` (J6 in the empty context: `· ⊢ J form`, `· ⊢ ψ : 𝔽`, `· ⊢ a : {ψ}J`), with ū as symbols; and **the shape rule:** ψ is a conjunction of proposition symbols, that is, an expression built from the `Υ_p` (C9), `⊤` and `∧` alone. The shape rule is a condition on syntax, as P4's on φ is | a constant `f{ℓ̄} : {J ∣ ψ ↪ a}[ℓ̄]` with **no equation of its own**. J6 gives `[ψ] ⊢ out_s(f{ℓ̄}) = a(*)`, and gives nothing where ψ is not true. It is inside the theory, where Δ5's assumed definition is not, because it adds nothing that is not already there: "Unsealing", below the table |
| Δ7 | symbol declaration `p ≤ ψ` (D25) | **the shape rule** of Δ6 for ψ: an expression built from the `Υ_q` of EARLIER symbol declarations, `⊤` and `∧` alone. It has no levels and no form | the constant `Υ_p : 𝔽` of C9 and the proof constant of C10. It is inside the theory for the reason that Δ6 is: "Unsealing", below the table |

**Unsealing (Δ6, Δ7, C9, C10).** *[argued; ours. The half about symbols is the paper's Remark 5: judgments are functorial in P.]* Write `t°` for t with `⊤` for every `Υ_p`. For a table T let T° be T with every symbol declaration (Δ7) left out, ° applied to every other entry, and with every sealed constant `f {ū} : {J ∣ ψ ↪ a}` replaced by the definition (Δ1) `f {ū} : {J° ∣ ψ° ↪ a°} := in_s(a°(*))`. Then T° is a table, and `Γ ⊢ 𝒥` over T gives `Γ° ⊢ 𝒥°` over T°. It is a replacement of constants through the whole table, proved entry by entry (Δ1, Δ3, Δ4 and Δ6 alike) and, for each, by induction on the derivations that its admission asks for.
- A rule uses a constant only through its row. C9 says of `Υ_p` that it is an element of 𝔽, and `⊤` is one (C8). C10's constant becomes a proof of `{⊤}[ψ°]` with ψ° a conjunction of `⊤`s, which is there already. Δ6.1 says of f its form, and over T° Δ1.1 gives f that form under °.
- ° puts a closed element of 𝔽 for a constant of 𝔽. So it commutes with substitution, and every instance of a rule stays one. That is J9's substitution at `α : 𝔽`, read at a constant; in particular `φ true` gives `φ° true` (J0).
- The conditions on syntax hold after ° as before: P4's on φ, S7's on a constructor's faces and B5's on ψ admit no symbol, so ° leaves those texts as they are. Which raw positions are dead (R3, "No visit") does not change either: cofibrations are positive, so a set of hypotheses can hold together exactly if it can with every symbol true.
- By the shape rule each ψ° is true (J0.2, C6). So `a°(*) : J°` (J5), and `in_s(a°(*)) : {J° ∣ ψ° ↪ a°}` (J6, its side condition by reflexivity): the new entry is admitted by Δ1.
- T has no equation for f. T° has one more, Δ1.2.

So a table with seals derives nothing at a form without seals that the unsealed table does not derive. In particular it is consistent if AnTT without C9 and Δ6 is. What is lost is canonicity: `out_s(f)` is a closed element that no equation reduces. What no theorem covers is in section 11.

## 9. How a raw term is read

The kernel does not build annotated terms. But a raw term is accepted by a run of the checker, and that run determines an annotated term. This section defines that **reading**. It is the thesis's direction: elaboration, from concrete trees to abstract syntax ((1.3∗2), p. 38).

### 9.1 The reading

The reading is a partial function. It takes a conjunctive context Γ (already read), a raw term, and a mode. The modes are the checker's own.

| mode | kernel | gives |
|---|---|---|
| `K form` | `check_sort` | a form J, or one of 𝕀, 𝔽, `[φ]` |
| `t ⇐ J` | `check` | an element of J |
| `t ⇒` | `infer_or_sort` | an element and its form. (In the kernel this mode also answers for a raw Π or extent that is no type, with a mark that is the form of no element: 9.4, the third difference) |
| `r : 𝕀`, `φ : 𝔽` | `check_dim`, `check_cof` | themselves: dimensions and cofibrations are read as written |

- **R1. Which function space.** A raw `(x : A) → B` is read by the reading of its two sides.
  - If both sides are read as `tm` of a type, it is `tm(Π(A, B))` (P1).
  - Otherwise it is the product J2, J3, J4 or J5 that its domain calls for.
  - A raw λ or application is read as the constant (`lam`, `app`) or as the framework's own, according to the form it is checked at or infers.
  - cooltt's elaborator makes the same choice. For a surface `(x : A) → B` it gives the code when both sides are codes and the framework's `Pi` otherwise (frontend/Elaborator.ml:67-86). It wraps checked introductions and inferred heads at `El` of a stable code in `ElIn` and `ElOut` (frontend/Tactics.ml:83-95, 118-126).
  - So no raw term is read as `(x : tm A) ⇒ tm B` standing alone. The theory never has to ask that the isomorphism P1 be an identity, which is what rules equating a "Kan Π" with a "pretype Π" would amount to.
- **R2. `tm`.** A raw term in a position where a form is asked, and which is no form former by its shape, is inferred. Its form must be `tp_ℓ` (that is, `tm(Type ℓ)`), and it is read as `tm_ℓ` of itself.
- **R3. Hypotheses: one visit per disjunct.** At a binder of `[φ]` the checker takes the disjuncts c₁, …, cₙ of φ relative to Γ and reads the raw body M once in each `Γ, [cₖ]`. (Which disjuncts the kernel takes, and where it makes a visit in another way, is under *Fewer visits, and others* below.) (The thesis does not treat hypotheses `[φ]` in contexts. Sterling–Angiuli do, in their Remark 48, by "left inversion".)
  - The binders are the nine rows of `cubical.md`'s table under "Dead positions":
