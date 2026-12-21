# The universe: V types and formal composite types

*Decision (b): "V types". This file gives the universe's Kan structure as AFH/CHTT III have it, with Angiuli's thesis Appendix B ("Intensional-style rules", pp. 157–164) as the rule text of record — leveled, generalized-algebraic, and which cooltt (TermBuilder.ml `Kan.V`, `Kan.FHCom`) and redtt (Val.ml) implement — line for line for the formal-composite rules (small differences, such as redtt's `cap` for a `coe` and its `gcom` for `com`, are noted where those rules are displayed below), with a different filler in `coe` at V (below) — and Mörtberg's Cartesian note as a second presentation: V types for univalence, formal composite types for composition at the universe, their introduction and elimination forms, their `coe` and `hcom`, the notion of equivalence the kernel fixes, and exactly which published result covers which formulation. AFH's paper prints neither Kan rule at a formal composite type; for `hcom` there AnTT follows the thesis (Fig. 4.2, the same rule as Appendix B's), not the longer rule in CHTT III's first arXiv version. Pointed at from "Universe" in the entry document. The Kan rules as equations between annotated terms, every letter with its form: `theory-universe.md`.*

## What is covered by what, first

Facts, not an argument. For the V/formal-composite universe, **canonicity is proved** for the *computational* system with validity imposed — AFH (CSL 2018), CHTT III, Angiuli's thesis Ch. 4 (Thm 4.77) — and Cavallo–Harper's canonicity theorem for the data schema (CH Thm 5.6, via their Prop. 5.3) is proved over exactly these universes. The *intensional* presentation a kernel implements — definitional-equality rules for `V`, `vin`, `vproj`, `box`, `cap` and the Kan equations — is Angiuli's thesis Appendix B, validity-free as printed, of which Angiuli writes "We conjecture but have not proven decidability or even canonicity for the system of rules below" (p. 157); ABCFHL's equational theory and cubical-set model use Glue, naming V plus a universe-composition former as the alternative that "factors Glue into two smaller type formers" (§2.12); Sterling–Angiuli's normalization and decidability theorem is for the Glue formulation. redtt and cooltt implement the V/fcom formulation (redtt Val.ml; cooltt `V`/`VIn`/`VProj`/`HCom` code/`Box`/`Cap`, SyntaxData.ml:48-60). So: consistency and computational canonicity — proved for the validity variant (modulo the cofibration-logic combination noted in `soundness-ledger.md`), expected via ABCFHL's model for the validity-free one; decidability of the definitional equality the kernel implements — conjectured by its author, expected by us. We follow the printed rules — no validity requirement on tubes — for the reason given at proposal 2 of the entry document (validity has no published construction once cofibration variables can occur in tubes); the alternative package there is the proved computational system, validity and all.

## V types

```
r : 𝕀    r=0 ⊢ A : Type ℓ    B : Type ℓ    r=0 ⊢ e : Equiv A B
──────────────────────────────────────────────────────────────
V r A B e : Type ℓ            r=0 ⊢ V r A B e ≡ A        r=1 ⊢ V r A B e ≡ B

V r A B e : Type ℓ    r=0 ⊢ u : A     v : B [r=0 ↦ e.fun u]
─────────────────────────────────────────────────────────      r=0 ⊢ vin r A B e u v ≡ u      r=1 ⊢ vin r A B e u v ≡ v
vin r A B e u v : V r A B e

V r A B e : Type ℓ    t : V r A B e
──────────────────────────────────────           r=0 ⊢ vproj r A B e t ≡ e.fun t     r=1 ⊢ vproj r A B e t ≡ t
vproj r A B e t : B [r=0 ↦ e.fun t | r=1 ↦ t]

vproj r A B e (vin r A B e u v) ≡ v          t ≡ vin r A B e (t|_{r=0}) (vproj r A B e t)     (β, η)
```
(Mörtberg's note §5.1, Fig. 2; AFH; cooltt's and redtt's `V`/`VIn`/`VProj`.) `r` is a dimension term; when it is a variable `i`, `V i A B e` is the line from `A` to `B` that univalence needs: `ua e := λi. V i A B e : Path (Type ℓ) A B`. V is Glue restricted to the single face `r = 0`; there is no `unglue` along arbitrary systems and no Glue-based equivalence-extension argument, which is the expressive price of (b). (In the rules `e.fun` and `e.snd`, `C.fst`, … name the positional fields `.0` and `.1` of the structures fixed below.) (The Kan equations below, and the prelude comments, keep App. B's short spelling `vin r u v`, `vproj r t e`, `box …`, `cap …` where the carried type data are clear from context.) In the kernel's terms **all four forms carry their type's data**: `vproj r A B e t` (cooltt's `VProj` carries the same) needs `e` to reduce to `e.fun t` on a neutral `t` when `r` becomes `0`, and `A`, `B` so that its rule — the carried data form a V type, the principal checks against it, the result is `B` — is decided wherever the term stands; data other than the principal's type's make a different V type and are refused by that check, so β and the `r = 0` face of a `vproj` cannot disagree. And `vin r A B e u v` **carries its whole type's data** — one step beyond the thesis's `Vin_r(M,N)` (Fig. 4.1, App. B), redtt's `VIn {r; tm0; tm1}` and cooltt's `VIn` (which carries the equivalence only) — for the reason under "Unstable formers as input" below: so that every premise of the rule above is decidable from the term wherever it stands, including where the type it is checked against has already computed to `A` or `B`. Nothing in evaluation or conversion reads `A`, `B`, `e` off a `vin`: `vproj` has its own annotation, the Kan rules at V take the type's, conversion's η is directed by the type. `V r A B e` is formed at any dimension term `r`.

**Composition at V** (Mörtberg §5.1.1): `hcom r s (V i A B e)⟨φ ↦ j.u⟩ u₀ ≡ vin i (hA[s]) (hcom r s B⟨φ ↦ j. vproj i u e | i=0 ↦ j. e.fun hA | i=1 ↦ j. hB⟩ (vproj i u₀ e))` with `hA := hcom r j A⟨φ ↦ u⟩ u₀` under `i = 0` and `hB` likewise under `i = 1`.

**Coercion at V** (Mörtberg §5.1.2) splits on whether the coercion direction is the V dimension. Across (`coe r s (z. V j A B e)`, `z ≠ j`): `vin j (coe r s (z.A) u) (com r s (z.B)⟨j=0 ↦ z. e.fun (coe r z (z.A) u) | j=1 ↦ z. coe r z (z.B) u⟩ (vproj j u e[r]))`. Along (`coe r s (i. V i A B e) u`): project, coerce in `B`, and correct using the contractibility of the fiber of `e[s]` under `s = 0`, extended by compositions with a diagonal face `r = s` that force the coercion to be the identity when `r = s` (App. B p.163; Mörtberg §5.1.2 is a variant of the same idea). One choice inside this rule is visible to users: with the filler redtt implements (composing `1 ⇝ s` in the correction; cooltt shares that direction and nothing else, below), `coe 0 1 (i. V i A B e) a` computes to `coe 0 1 (_.B) (e.fun a)`, so the thesis's `uaβ` (Thm 4.105, the *path* `λi. coe i 1 (_.B) (e.fun a)`) typechecks as written; App. B's printed filler wraps an extra empty composition around that. Neither makes `uaβ` definitional — `coe` along the constant line `_.B` is not the identity (no regularity). Written out from redtt's source (Val.ml:738-819), in this file's notation (direction `r ⇝ s`, `x` the line variable, `u : V r A[r] B[r] e[r]`, App. B's letter names):

```
N := coe r s (x.B) (vproj r u e[r])                                               : B[s]
-- under s = 0, where e[s] = e[0] : Equiv A[0] B[0]:
F := Fiber (e[0].fun) N  =  (a : A[0]) × Path B[0] (e[0].fun a) N
C := (e[0].snd) N : IsContr F                                    -- center, contraction toward the center
O := hcom 1 0 F ⟨ r=0 ↦ y. (C.snd (u , λ_. N)) @ y  |  r=1 ↦ _. C.fst ⟩ (C.fst)    : F
     -- under r=0 ∧ s=0, N ≡ e[0].fun u, so (u, λ_.N) : F           (Fig. 4.2's O; redtt :782-806)
-- everywhere:
P := hcom 1 s B[s] ⟨ r=0 ↦ _. N  |  r=s ↦ _. N  |  s=0 ↦ y. (O.snd) @ y ⟩ N        : B[s]   (redtt :814-817)
coe r s (x. V x A B e) u  ≡  vin s (O.fst) P
```
Boundary: at `y = 1` every face is `N`; under `s = 0`, `P = (O.snd) @ 0 = e[0].fun (O.fst)` as `vin` requires; under `r = s`, `O.fst = u` and `P = N = vproj r u e[r]`, so the result is `u` by η; under `s = 1`, `P = hcom 1 1 … = N = coe r 1 (x.B) (vproj r u e[r])` — the `uaβ` computation. Versus print: App. B p.163 has `O` with the `r = 0` face only and `P := hcom 1 0 B[s] ⟨ s=0 ↦ y. O.snd @ y | r=s ↦ _. vproj r u e[r] ⟩ N`; the thesis's Fig. 4.2 (the validity package) adds `r = 1 ↦ _. C.fst` on `O` and `s = 1 ↦ _. N` on `P`; redtt takes Fig. 4.2's `O` and the `P` above (composing `1 ⇝ s` with faces `r = 0`, `r = s`, `s = 0`). Same boundary all three; Fig. 4.2 and redtt both give `coe 0 1 (ua e) a ≡ N = coe 0 1 (_.B) (e.fun a)`, App. B's print wraps an extra composition around it. We take redtt's, record it as a deviation from print, and pin that equation and `uaβ`-as-a-path as fixtures. *The sources compared* (`theory-universe.md` 15.3 has the table). cooltt's is another rule: one for every V line, with no split into across and along; along, its `O` has App. B's one face and its `P` composes `1 ⇝ s` with the faces `r = s` and `s = 0` only (TermBuilder.ml:530-597). What redtt's face `r = 0` on `P` gives is a printed clause: `coe 0 s (i. V i A B e) a` is `vin s a (coe 0 s (_.B) (e.fun a))`, with no composition, as AFH print it (CSL 2018 p. 6:13) and CHTT III has it as a rule (p. 8). Neither of the thesis's two uniform rules has that. In turn Fig. 4.2's at `r = 1` is CHTT III's clause for `1 ⇝ s`, and redtt's is not. (The prelude term `coe:V/along` is this, transcribed; the kernel checks it at a type stating its boundary under `r = s`, and the tests pin the `uaβ` form and the path through the center.)

## Formal composite types

Composition at the universe does not reduce: `hcom r s (Type ℓ)⟨φ ↦ i.B⟩ A` with `r ≠ s` and no `φ` true *is* a type — App. B has no separate "fcom" former, the generic `hcom` at `Type_k` simply has introduction and elimination forms `box`/`cap` (Mörtberg §5.2, Fig. 3, writes it as a former `fcom`; same rules):

```
r s : 𝕀    φ cof    φ, i ⊢ B : Type ℓ    A : Type ℓ [φ ↦ B[r/i]]
──────────────────────────────────────────────────────────────────
hcom r s (Type ℓ)⟨φ ↦ i.B⟩ A  =: F : Type ℓ          r=s ⊢ F ≡ A       φ ⊢ F ≡ B[s/i]

F : Type ℓ    φ ⊢ u : B[s/i]     u₀ : A [φ ↦ coe s r (i.B) u]
──────────────────────────────────────────────────────────     r=s ⊢ box … u₀ ≡ u₀     φ ⊢ box … u₀ ≡ u
box r s A ⟨φ ↦ (i.B) u⟩ u₀ : F

F : Type ℓ    t : F
──────────────────────────────────────────────              r=s ⊢ cap … t ≡ t      φ ⊢ cap … t ≡ coe s r (i.B) t
cap r s A ⟨φ ↦ i.B⟩ t : A

cap r s A ⟨φ ↦ i.B⟩ (box r s A ⟨φ ↦ (i.B) u⟩ u₀) ≡ u₀          t ≡ box r s A ⟨φ ↦ (i.B) t⟩ (cap r s A ⟨φ ↦ i.B⟩ t)      (β, η)
```
An element of a composite of types is a `box`: an element of the cap type together with elements of the tube types at the far end, agreeing after coercion back along the tubes, and agreeing *with each other* where two written faces overlap (App. B's premise `Nᵢ : Bᵢ⟨r'/y⟩ [ξⱼ ↪ Nⱼ]`; both coercing to the cap does not make two sides definitionally equal, so the premise is checked pairwise, not derived). In the kernel's terms `cap r s A ⟨φ ↦ i.B⟩ t` carries its composite's data (cooltt's `Cap` likewise) — the tubes because a `cap` on a neutral reduces under a face only by them, and with `A` its rule is: the carried data form a composite type, the principal checks against it, the result is `A`; and `box r s A ⟨φ ↦ (i.B) u⟩ u₀` **carries its whole type's data** — the cap type and the tube each side lives in, which redtt's `Box {r; r'; cap; sys}` and the thesis's Chapter 4 syntax (Fig. 4.1 p.73) omit, and which App. B prints as a gray subscript `A, y.Bᵢ` on `box` (Fig. B.1 p.158 and the `box` rule p.164; the thesis does not say in words what gray marks: p.158's sentence that the rules omit most type and term annotations prints its two examples' annotations in gray, Fig. B.1 prints every eliminator's annotation and `box`'s in gray, and p.157 says type annotations were added to elimination forms, which `box` is not) — so that every premise of the rule above is decidable from the term wherever it stands ("Unstable formers as input" below). A box reduces by its sides and cap alone; nothing in evaluation or conversion reads the carried `A` or tubes (conversion's η goes through `cap` with the TYPE's tubes).

**The two Kan rules at a formal composite type.**
The two displays below show what the kernel implements; the notes under each say which line of Angiuli's thesis App. B p.164 each displayed line is, and which kernel term or function carries it.
The same rules stand as source comments over the checked term `hcom:composite` in `crates/antt-terms/src/prelude.rs`.
They were compared with the printed page by reading only (every direction, endpoint, face and cap argument, by three readers working from page images; no test compares them), and no line was found to differ in content.
Open question, not settled here: whether AnTT's own statement of these two rules, here and in the two source comments, or App. B's printed page is their text of record.

