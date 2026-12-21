# The theory of AnTT: telescopes, records, data

*Sections 14 and 17 to 23 of AnTT's theory. `theory.md` has sections 0 to 13 and says how the tables are read; `theory-universe.md` has sections 15 and 16. Pointed at from `theory.md`, sections 0, 8, 9, 10, 12 and 13.*

*What this file is.* What the annotated form of a data declaration is, when it is admitted, which constants and equations it adds, and how the kernel's raw terms are read as terms of that theory. It says in `theory.md`'s own terms what `signatures.md`, `eliminators.md`, `hits.md`, `indexed-families.md` and `kan-data.md` say on raw terms. Tables: M (telescopes), S (the declaration), B (boundary terms), BT (boundary terms, typed), N (what a declaration adds), E (eliminators), G (Kan operations at data). Rows R8 to R13, K7 to K10, K13, Δ3a and Δ4a continue tables of `theory.md`.

*How it was checked.* In three readings. One opened every cited page of the thesis, of Cavallo–Harper and of Angiuli's thesis as an image. One attacked the rows with programs and on paper, and read the kernel and the reference checker for rules without a row. After the letters were changed, one compared the new text with the reviewed one row by row. (`theory.md`, section 0, says what "both checkers" are.)

*Tags.* [RUN]: a program gave it on both checkers. A name after RUN is a program of section 23, not a row, even where it begins like one: B5a, G1p, K7a, R11a, X01 and H1-accept-… are programs. [READ]: the code or document named was read. [ARGUED]: reasoning that no program has checked. How each page of a source was seen is in 22.2.

**Words.** A **face** of a constructor is a pair `ξ_h ↦ m_h`: its **equation** and its **term**. A **sort** is one family of a declaration, as in `signatures.md`. (The thesis's "sort" is any judgment `J : □`: `theory.md`, section 0, "form".) "R1" to "R6" without a file's name are `theory.md`'s rows. `signatures.md`'s restrictions are written "sig-R1" to "sig-R6".

**Letters.** A table to look things up in. Pass over it at a first reading: each section says what its letters are.

| letter | stands for |
|---|---|
| k; n | the number of an entry of a telescope, or of a field of a constructor (the fields are a telescope); the length of a telescope |
| σ, τ | sorts of a declaration |
| j; c, c′ | the number of a constructor in its declaration; a constructor, and an earlier one |
| h, g | the numbers of a constructor's faces, or of a composite's tubes |
| `ī`, `r̄`, `∣ī∣` | a constructor's dimension parameters; dimensions put for them; how many there are |
| z, w | the bound variable of a line (of types, of parameters, of indices) |
| y | the bound variable of a tube |
| v, `v̄` | variables over infinitary domains |
| `r ⇝ s`; `r′ ⇝ s′` | the direction of the operation that a row is about; the direction of a composite or a formal coercion that it meets |
| t, `t̄`; b, `b̄` | an element, a tuple of elements (`t_k` its k-th entry); in `⟨φ ↦ y. t⟩(b)`, t is the tube and b the cap; in a list of tubes, `t₁`, `t₂`, … are the tubes |
| d, `d̄` | cap and tube packed into one partial element (20.1) |
| `p̄`; x, `x̄`, `xᴰ`; `ā` | parameters; the variables of a telescope, a constructor's fields above all, and the hypothesis for a recursive one; the arguments given, in a boundary term, to an earlier constructor or to a recursive field |
| `f_k`, `t.f̄` | a field of a constructor or of a record; the tuple of a record's projections |
| i, i′ | two of the dimensions `ī` |
| `ē`; `ē′`; `δ̄` | THE target indices of the constructor at hand; the indices of a recursive field; any other tuple of indices |
| m, m′, `m_h` | boundary terms |
| `q_c`, `q̄` | a method, all the methods. (`eliminators.md` writes `m_c`) |
| `P_τ`; `C_τ`, `R_c`; `R{ū}` | a motive; a family and a case (19.4); a declared record's former (`theory.md`'s letter) |
| μ | a mark: `hcom` or `com` |
| ū, `ℓ̄`; ℓ, κ, ν, `ℓ_k` | level parameters (as in `theory.md`), levels put for them; a declaration's universe level, the motives' level, the level of an external field, of a telescope's entry |
| ξ; φ, ψ | the equation of a face; other cofibrations |
| Θ; `Γ_P`, `Δ_σ`, Φ, Ψ, Ψ′ | a telescope; the parameters, a sort's indices, a constructor's fields, a recursive field's infinitary domains, what is left of those after some arguments |
| Σ, 𝒟, 𝒞 | the table before the declaration; a declaration; a constructor's data |

Sections 15 and 16 keep the letters of Angiuli's App. B, which differ: there `r ⇝ r′` is the operation at a composite, and `s ⇝ s′` the composite's own direction. Each file's letters hold within that file.

**Several tubes.** `hcom^{r⇝s}_A⟨φ₁ ↦ y. t₁ ∣ φ₂ ↦ y. t₂ ∣ …⟩(b)`, with any number of tubes, possibly none, abbreviates H1's one cofibration and one partial element: `φ = φ₁ ∨ φ₂ ∨ …` (⊥ when there is no tube), and the tube is the split `[φ₁ ↦ t₁ ∣ φ₂ ↦ t₂ ∣ …]`. It presupposes that the tubes agree where two of their cofibrations hold. The same for `com`. B5 and G8 use it.

## 14. Telescopes

Data declarations, records and the Kan operations at both speak of lists of types, each over the earlier ones. This section fixes the notation once. Nothing in it is a new constant: every row is an abbreviation over sections 5 to 8.

| # | notion | definition |
|---|---|---|
| M1 | **telescope of types** | `Γ ⊢ Θ tele`, for `Θ = (x₁ : A₁ @ ℓ₁) … (xₙ : Aₙ @ ℓₙ)` with n ≥ 0, means `Γ, x₁ : tm(A₁), …, x_{k−1} : tm(A_{k−1}) ⊢ A_k : tp_{ℓ_k}` for each k. Every entry is a TYPE: no entry is one of the forms J2 to J7, and none is 𝕀, 𝔽 or `[φ]`. `Θ ≤ ℓ` means `ℓ_k ≤ ℓ` for each k (section 5's ≤). The raw telescope drops the `@ ℓ_k` (R6) |
| M2 | **tuple** | `Γ ⊢ t̄ : Θ` means `Γ ⊢ t_k : tm(A_k[t̄_{<k}/x̄_{<k}])` for each k. `t̄ = t̄′ : Θ` is componentwise. `Γ, x̄ : Θ` is Γ extended by the n variables. `{φ}Θ` and `(z : 𝕀) ⇒ Θ` are read componentwise too: a partial tuple, a line of tuples |
| M3 | **iterated Π and product** | for `Γ, x̄ : Θ ⊢ B : tp_ℓ`: `Π*(Θ; B) := Π(A₁, x₁ ↦ Π(A₂, x₂ ↦ … B))`, a type at `ℓ₁ ⊔ … ⊔ ℓₙ ⊔ ℓ` (P1). `Π*(·; B) = B`. `lam*(x̄ ↦ t)` is the iterated `lam`. `f t̄` is the iterated `app(f)(t)`. For a form J, `(x̄ : Θ) ⇒ J` is J2 iterated, with the framework's own abstraction and application |
| M4 | **coercion of a tuple**, `mcoe` | for `Γ, z : 𝕀 ⊢ Θ tele`, `r, s : 𝕀` and `t̄ : Θ[r/z]`, the tuple `mcoe^{r⇝s}_{z.Θ}(t̄) : Θ[s/z]` is defined entry by entry: `mcoe^{r⇝s}_{z.Θ}(t̄)_k := coe^{r⇝s}_{w. A_k[w/z][mcoe^{r⇝w}_{z.Θ}(t̄)_{<k}/x̄_{<k}]}(t_k)`. Each entry goes along its own type, taken at the line and at the FILLERS of the earlier entries. By H5, `mcoe^{r⇝r}(t̄) = t̄`. The levels `ℓ_k` cannot mention z: a level is in no context (section 5) |
| M5 | **composition of a tuple**, `fill` | Given: `Γ ⊢ Θ tele`; marks `μ̄ ∈ {hcom, com}ⁿ`, where `μ_k = hcom` is allowed only if `Γ ⊢ A_k : tp_{ℓ_k}` holds without the earlier variables; `r, s : 𝕀`; `φ : 𝔽`; `b̄ : Θ`; and `t̄ : (y : 𝕀) ⇒ {φ}Θ` with `t̄(r)(*) = b̄` under φ. The tuple `fill^{r⇝s}_{Θ;μ̄}(φ; t̄; b̄) : Θ` is defined entry by entry. (`t̄` is the function of y, not an open term.) Where `μ_k = hcom`: `fill^{r⇝s}_k := hcom^{r⇝s}_{A_k}⟨φ ↦ y. t_k(y)(*)⟩(b_k)`. Where `μ_k = com`: `fill^{r⇝s}_k := com^{r⇝s}_{w. A_k[fill^{r⇝w}_{<k}/x̄_{<k}]}⟨φ ↦ y. t_k(y)(*)⟩(b_k)`, with `com` as H3 defines it. It is well formed because, under φ, the earlier fillers at w are the earlier tubes at w (H5) |
| M6 | **the two Kan equations at records** (P3's) | `coe^{r⇝s}_{z.Rec(Θ)}(t) = rec(mcoe^{r⇝s}_{z.Θ}(t.f̄))` and `hcom^{r⇝s}_{Rec(Θ)}⟨φ ↦ y.t⟩(b) = rec(fill^{r⇝s}_{Θ;(hcom,com,…,com)}(φ; (y ↦ [φ] ↦ t.f̄); b.f̄))`, where `t.f̄` is the tuple of t's projections. The marks go by position alone: the first field by `hcom`, every later one by `com`, whatever its type says. The same at a declared record (Δ4a). With n = 0 both right sides are `rec()` [RUN: M6-accept-records, M6-accept-declared-record] |

## 17. Data: the declaration

This section says when a data declaration is admitted (table Δ3), in the terms of sections 2 to 8. The thesis has no schema. Its booleans come with Martin-Löf type theory (Fig. 1.1, p. 46, by "include ML_base", (6.4∗1), p. 139), and (6.4∗5), pp. 139-140, adds the equations for their `coe` and `hcom`. It then adds "a single higher inductive type, the circle" ((6.4∗6), p. 140) (D12). What follows is Cavallo–Harper's schema (CH Def. 3.1 and 3.2, pp. 8-9; Fig. 2, p. 10) in the thesis's style: a declaration is a piece of syntax, and section 18 says which constants and equations it adds to the theory.

### 17.1 Its annotated form

```
𝒟  ::=  data {ū}  Γ_P ▷ ℓ ;   (X_σ : Δ_σ)_σ ;   c₁ : 𝒞₁, c₂ : 𝒞₂, …          at least one sort; any number of constructors, in order
𝒞  ::=  ( Φ ; ī ; σ ; ē ; ξ₁ ↦ m₁, ξ₂ ↦ m₂, … )                             any number of dimensions and of faces
Φ  ::=  f₁, f₂, …                                                           any number of fields
f  ::=  ext (x : A @ ν)^μ    ∣    rec (x : (v̄ : Ψ) → X_τ ē′)^μ               μ ∈ {hcom, com}
```

| part | what it is |
|---|---|
| `ū` | the level parameters (T5, D6) |
| `Γ_P` | the **parameters**, a telescope of types. They are the same throughout the declaration |
| `ℓ` | the **universe level**, one level expression over ū for all the sorts |
| `X_σ : Δ_σ` | a **sort** with its **index telescope** |
| `c : 𝒞` | a **constructor**: its fields Φ, its dimension parameters `ī`, the sort σ it constructs, its **target indices** `ē`, and its faces |
| `ext (x : A @ ν)` | an **external field**: a field of a type A, at level ν, that was there before the declaration |
| `rec (x : (v̄ : Ψ) → X_τ ē′)` | a **recursive field**: a family of elements of the sort τ at the indices `ē′`, over the telescope Ψ of **infinitary domains** (empty for an ordinary recursive field) |
| `μ` | the field's **mark**: how `hcom` composes it under the constructor (G1). It matters only in a plain declaration |
| `ξ_h ↦ m_h` | a **face**: its equation, between dimensions, and its term, a **boundary term** (17.3) |

- A constructor with no dimension parameter is a **point constructor**. One with at least one is a **path constructor**, whether or not it has faces.
- `ext(Φ)` is the telescope of Φ's external fields, in order.
- `X_σ` and `c` are new constants. What tells two declarations apart is their place in the table, not a name. The rules on names (`signatures.md`, "Names") are about text and are no part of the theory.
- **What the raw declaration keeps.** The kernel is handed this structure (`DataSig` in `data.rs`) without the levels `@ ν` of the entries and without the marks. R13 says how both are recovered.

### 17.2 When it is admitted

Σ is the table before the declaration. `⊢_Σ` is a judgment over Σ alone: none of the declaration's own constants exists there. All judgments take ū as symbols (section 5, "Levels"). `Σ₀ ⊆ Σ₁ ⊆ Σ₂ ⊆ … ⊆ Σ + 𝒟` are the stages of 18.1.

| # | part | condition | `signatures.md` |
|---|---|---|---|
| S1 | parameters | `· ⊢_Σ Γ_P tele`. Their levels are not bounded by ℓ | sig-R3 |
| S2 | sorts | `p̄ : Γ_P ⊢_Σ Δ_σ tele` and `Δ_σ ≤ ℓ`, for each σ | sig-R6 |
| S3 | external field `f_k` | `p̄ : Γ_P, ext(f_{<k}) ⊢_Σ A : tp_ν` and `ν ≤ ℓ` | sig-R1, sig-R6 |
| S4 | recursive field `f_k` | `p̄ : Γ_P, ext(f_{<k}) ⊢_Σ Ψ tele`, `Ψ ≤ ℓ`, and `p̄ : Γ_P, ext(f_{<k}), v̄ : Ψ ⊢_Σ ē′ : Δ_τ` | sig-R1, sig-R6 |
| S5 | target | `p̄ : Γ_P, ext(Φ) ⊢_Σ ē : Δ_σ` | sig-R1 |
| S6 | faces: their equations | each `ξ_h` is ONE equation `i = 0`, `i = 1` or `i = i′`, with i and i′ two different dimensions of `ī`. No equation is given twice, in either orientation. A point constructor has no face | sig-R4 |
| S7 | faces: the grammar | each `m_h` is a boundary term of the constructor (17.3) | sig-R2 |
| S8 | faces: typed | for the j-th constructor: `p̄ : Γ_P, x̄ : ⟦Φ⟧, ī : 𝕀, [ξ_h] ⊢_j m_h ∷ σ @ ē`, the judgment of 17.4, which types `m_h` node by node. It gives `m_h : tm_ℓ(X_σ p̄ ē)` over `Σ_{j−1}` | sig-R4 |
| S9 | faces: they agree | `p̄ : Γ_P, x̄ : ⟦Φ⟧, ī : 𝕀, [ξ_h ∧ ξ_g] ⊢_{Σ_{j−1}} m_h = m_g : tm_ℓ(X_σ p̄ ē)`, for each h and g | sig-R4 |
| S10 | marks | `μ_k = hcom` only if the type of field k in `⟦Φ⟧` is a type over `p̄ : Γ_P` alone | `kan-data.md` |

- **`⟦Φ⟧`, the fields as a telescope** over `p̄ : Γ_P` in Σ₀. An external field gives `(x : A @ ν)`. A recursive field gives `(x : Π*(Ψ; X_τ p̄ ē′) @ ℓ)`. Its level is ℓ because `Ψ ≤ ℓ` (M3).
- **Strict positivity is S3, S4 and S5.** They are judged over Σ, and in a context without the recursive fields. So a sort can stand only at the end of a recursive field's type. There is no positivity check, because there is nothing to check (`signatures.md`, "Why strict positivity cannot be violated").
- **Every parameter, index, field and infinitary domain is a type** (M1). So `(f : 𝕀 → A)` is no field, and 𝕀 is no infinitary domain [RUN: S1-reject-param-line, S3-reject-field-line].
- **A recursive field and a target name their sort bare:** at the declaration's own ū and `p̄`. That is why neither is written in 𝒞.
- **Dimensions come last,** after all fields. No field's type, no index term and no infinitary domain can mention one. A boundary term can.
- **Not imposed:** CH's condition that the list of faces be "either empty or valid" (Def. 3.2 B(d), p. 8) (D15).
- **Not expressible:** sorts indexed over sorts or constructors of the same declaration, a sort under another type former (`List (X ē)`), a recursive field of path type, induction-recursion (sig-R5).
- **S8 and S9 over `Σ_{j−1}`.** That stage has the formers, `fcoe`, and the earlier constructors with their boundaries, and none of the declaration's Kan equations (18.1). The kernel types the faces with the WHOLE declaration in view. That judges the same. By S7 a face mentions no later constructor and no eliminator, so evaluation never meets one [ARGUED; READ: `data.rs`, the grammar of faces and their typing]. Nor does it meet the left side of a G row: G1 speaks of plain declarations, and one with a face is not plain; G2 states no equation; G3 to G8 have `coe` or `tcoe` at the head of their left sides, the grammar admits neither, and no rule that fires on a boundary term makes one [ARGUED]. What does fire: N4 of the earlier constructors, N5's end, H5, β and η at Π, the framework's rules under the hypotheses (C4; L2 on B5's tubes, which are a split), and Σ's own equations on the external terms [RUN: seven faces that would agree only by a G row, or by a rule that `fcoe` does not have, are refused by both checkers].
- **S11, the self-check.** The kernel also types everything that sections 18 and 19 derive from the declaration, and compares the two sides of E1 and E2, before it admits the declaration (`eliminators.md`, "the installation self-check"). **Only a build of the old kernel with debug assertions does**; the main kernel does in every build. A build without them admits on S1 to S10, and takes what sections 18 and 19 derive as its own code made it. A failure is reported as a fault of the kernel (`Internal`), not of the declaration. If K7 holds, what is derived is always well formed IN THE THEORY. Earlier the self-check could still fail, on raw text: one family of cases is known, a composition inside an index term of a face's composition. It is set out below this list. Now no case is known.
- **Refusals at admission that have no S row** are about raw text: names, holes and metavariables, the bound on written levels, resource limits, the grammar of raw terms (`raw-terms.md`).

**The case where S11 would earlier refuse what S1 to S10 admit**.

```
data Two : Type 0 where
  a : Two
  b : Two
data D : (x : Two) → Type 0 where
  p : D a
  m : (k : 𝕀) → (i : 𝕀) → D a
        [i = 0 ↦ hcom 0 1 (D (hcom 0 1 Two [k = 1 ↦ _. a] a)) [k = 0 ↦ _. p] p]
```

The face's term is a composite (B5) at the index `hcom 0 1 Two [k = 1 ↦ _. a] a`, which equals `a` (G1). S1 to S10 hold. The derived type of m's method reads that composite in the motive (19.2, B5), by a `com` whose line mentions the index term. `com` is no raw term (H3): lowered to `hcom` and `coe`, its line is written again under each tube. So the index term is copied, as raw text, under the tube's `k = 0`. There the index's own tube, on `k = 1`, stands in a dead position, where raw text had to be `[]` (D22 as it stood). So the derived raw type did not check, and both checkers refused D as `Internal`. With the index `a`, or with the inner tube on `k = 0`, both accepted [RUN: `s11/`]. Now nothing is typed in a dead position (R3, "No visit"), the copy is a raw term like its original, and D is admitted as it stands [RUN on a scratch build of the kernel, which had the walk's classes and not 17.3's lengths: this text, and 1,643 generated declarations of the family].

**Two properties of a declaration** decide which Kan equations it gets (section 20). Both are read off 𝒟 as a whole, never off one sort or one type.

| property | means |
|---|---|
| **plain** | no constructor has a dimension parameter, and every `Δ_σ` is empty |
| **closed** | `Γ_P` is empty, and every `Δ_σ` is empty. (Level parameters do not count. Path constructors do not count) |

### 17.3 Boundary terms

A boundary term of the j-th constructor is an annotated term like any other. The grammar cuts out those on which the eliminator's methods can be stated (19.2). Its variables are `p̄`, the fields `x̄`, the dimensions `ī`, and whatever B4 to B6 bind on the way.

An **external term** is a term over Σ that mentions no recursive field. It may mention the parameters, the external fields, the variables bound by B4, and the dimensions in scope. It is a TERM: on raw text, of `raw-terms.md`'s class t, so no dimension, no cofibration and not `*`, though it stands as the argument of an application, where the walk alone would take those. This grammar holds it to that (`InvalidSignature`; earlier, S8's typing did). So `f 0`, with f a field of one domain, is no boundary term.

| # | boundary term | where | conditions of shape |
|---|---|---|---|
| B1 | `x ā` | x a recursive field | `ā` external terms, possibly none, and no more than x has infinitary domains |
| B2 | `c′(p̄; ā)` | c′ an earlier point constructor | at the declaration's own ū and `p̄`. At an external field of c′ an external term; at a recursive field a boundary term |
| B3 | `c′(p̄)(ā)(r̄)` | c′ an earlier path constructor | the same, fully applied. Each of `r̄` is 0, 1 or a dimension in scope: a variable of the class dimension. This grammar tests that (`InvalidSignature`), since the walk would take any argument there |
| B4 | `lam(v ↦ m)` | at a length above 0 (below) | m a boundary term. On raw text it is `λx. m` alone: `λ𝕀`, `λ𝔽`, `λ[φ].` and `⟨i⟩` begin no boundary term |
| B5 | `hcom^{r′⇝s′}_{X_τ p̄ δ̄}⟨ψ₁ ↦ y. m′₁ ∣ ψ₂ ↦ y. m′₂ ∣ …⟩(m)`, with any number of tubes, possibly none | at a sort of the declaration, at its own `p̄` | m and each `m′` boundary terms, each tube with its own; `δ̄` external, and as many as `Δ_τ` is long; r′ and s′ are 0, 1 or dimensions in scope; each ψ is built from ⊤, ∧, ∨ and equations between such (on raw text the walk tests that, as `IllSorted`: a face's context has no cofibration variable; this grammar adds, and tests first, that ψ is external in what it mentions, so no recursive field and no sort, constructor or eliminator of the declaration, and that it holds no proposition symbol: `InvalidSignature`). (`⊥` is the equation `0 = 1`, by C8, so it may be written too: both checkers took `j = 0 ∨ ⊥` [RUN]. Alone it is a tube that cannot hold: the bullet of that name under this table) |
| B6 | `fcoe^{r′⇝s′}_{z. X_τ p̄ δ̄(z)}(m)` | at a sort with `Δ_τ` not empty | m a boundary term; `δ̄` external, and as many as `Δ_τ` is long; r′ and s′ as in B5 |

- **Each boundary term is read at a length** (that arities are counted is ruled, that they are counted in this form is ours): the number of arguments that it still takes, which is the length of its position's telescope Ψ′ in 17.4. All of it is counted on the text, and nothing is computed.
  - A face's term, B5's m and each m′, and B6's m are read at 0.
  - In B2 and B3 the argument at a recursive field with n infinitary domains is read at n.
  - B4 at n + 1 has its m at n. At 0 there is no B4.
  - B1 at n is a field with `n + |ā|` infinitary domains.
  - B2, B3, B5 and B6 stand at 0 only.

  So `f` alone, with f a field of one domain, is a boundary term at 1 (`node f`) and none at 0. In a dead tube nothing is typed, so the counts are the grammar's own.
- Nothing else is a boundary term: no eliminator, no `coe`, no defined function applied to an element of a sort, no later constructor and not the constructor itself [RUN: B-reject-coe-in-face, B-reject-elim-in-face, B-reject-later-constructor, B-reject-itself].
- **B5's tubes are a list, not a split.** In an annotated term the several tubes ARE one split (H1; "Several tubes" above). The grammar looks through that one split and asks each component to be a boundary term. A tube on a ψ with several disjuncts counts as one tube for each disjunct, all with the one raw body (R3): the grammar and 19.2 look through that split too [RUN: B-accept-tube-faces-or-and]. A split anywhere else is no boundary term, and a split WRITTEN as one tube's body is refused [RUN: B5e three tubes and B5d none accepted, B5f refused]. CH's globular torus (`accept/hits/GlobularTorus`) has two tubes with different bodies.
- **A tube that cannot hold** under the face's own equation and the enclosing tubes may be written. Its body is a boundary term at 0 and a raw term, like any tube's, and S8 types nothing in it (R3, "No visit"). 19.2 reads it like any tube, and writes what it reads under that tube's own ψ, so what is dead stays dead. In the theory such a tube is no tube. (Without "No visit" it could not be written: its raw text would have to be `[]`, and `[]` is no boundary term [RUN: B5a, B5b, B5c refused].)
- **Narrower than CH's grammar in one place.** CH Def. 3.1, p. 8, has application `app(m, M)` of any boundary term m to an ordinary term M. AnTT has it only with a field variable at the head (B1): `(the (S → Q) (λv. f v)) s` is refused [RUN: `fixtures/reject/theory/B1OnlyAFieldVariableIsApplied`]. Nothing is lost: CH's Fig. 2, p. 10, has the rule →-β, and the reduct is in the grammar.
- A declaration that has a face has a path constructor, so it is not plain, and `hcom` at its sorts is never computed away (G2). That is what makes B5's reading in the motive (19.2) agree with what the term is.

### 17.4 Boundary terms, typed

S8 types a face's term ALONG the grammar, node by node. CH too give boundary terms a judgment of their own (Fig. 2, p. 10, "Boundary term typing rules") [IMAGE, two readers]. Theirs is binary, `M ≡ M′ : B`, with rules of computation of its own; this table is its unary half, and the last bullet but one below says what that leaves owed. One typing at the root would not do. That `mᴰ` has its type (19.2, K7) needs a fit at every node: `q_{c′} ā⁺` lands in the motive at c′'s OWN target indices, so those must equal the indices asked at that place. From a typing at the root that would follow only by inverting an equation of forms, `tm(X_τ′ p̄ ē_{c′}) = tm(X_τ p̄ δ̄)`, to `τ′ = τ` and `ē_{c′} = δ̄`. The theory does not assert that (J8; K0's (I) and K9 are not proved).

**Contexts.** Ξ is the face's context, `p̄ : Γ_P, x̄ : ⟦Φ⟧, ī : 𝕀, [ξ_h]`, with what B4 and B5 bind on the way: `v : A`, and `y : 𝕀, [ψ]`. **`Ξᵉ` is Ξ without the recursive fields.** It is a context over Σ, and external terms are judged there.

**Positions.** A position over Ξ is `(v̄ : Ψ′) ▷ τ @ δ̄`: a telescope with `Ξᵉ ⊢_Σ Ψ′ tele` and `Ψ′ ≤ ℓ`, a sort τ of 𝒟, and `Ξᵉ, v̄ : Ψ′ ⊢_Σ δ̄ : Δ_τ[p̄]`. It stands for the type `Π*(v̄ : Ψ′; X_τ p̄ δ̄)`. With Ψ′ empty it is written `τ @ δ̄`.

**The judgment** `Ξ ⊢_j m ∷ (v̄ : Ψ′) ▷ τ @ δ̄`: m is a boundary term of the j-th constructor at that position. Two telescopes are equal, `Ψ = Ψ′ tele`, when they have one length and the same levels, and their entries are equal types, each over the earlier ones. (`∷`, `▷` and `@` are used so in this subsection only. `w̄` here names the variables of a field's own domains, to keep them apart from the position's `v̄`. `ē_{c′}` is the target of c′.)

| # | m | the position | premises |
|---|---|---|---|
| BT1 | `x ā`, with `rec (x : (w̄ : Ψ) → X_τ ē′)` a field of Φ and `ā` of length k, at most that of Ψ | `(v̄ : Ψ′) ▷ τ @ δ̄`, at the field's own sort | `Ξᵉ ⊢_Σ ā : Ψ_{≤k}`; `Ξᵉ ⊢_Σ Ψ_{>k}[ā] = Ψ′ tele`; `Ξᵉ, v̄ : Ψ′ ⊢_Σ ē′[ā, v̄] = δ̄ : Δ_τ[p̄]` |
| BT2 | `c′(p̄; ā)`, with c′ an earlier point constructor `(Φ′; ; τ; ē_{c′}; )` | `τ @ δ̄`, at the sort c′ constructs | at an external field `(x′ : A′)` of Φ′: `Ξᵉ ⊢_Σ a : tm(A′[p̄, āᵉ])`. At a recursive field `(x′ : (w̄ : Ψ″) → X_τ″ ē″)`: `Ξ ⊢_j a ∷ (w̄ : Ψ″[p̄, āᵉ]) ▷ τ″ @ ē″[p̄, āᵉ, w̄]`. And `Ξᵉ ⊢_Σ ē_{c′}[p̄, āᵉ] = δ̄ : Δ_τ[p̄]` |
| BT3 | `c′(p̄)(ā)(r̄)`, with c′ an earlier path constructor `(Φ′; ī′; τ; ē_{c′}; …)` | as in BT2 | BT2's three. `r̄` has the length of `ī′` |
| BT4 | `lam(v ↦ m)` | `(v : A, v̄ : Ψ′) ▷ τ @ δ̄` | `Ξ, v : A ⊢_j m ∷ (v̄ : Ψ′) ▷ τ @ δ̄`. The `lam` is P1's at the position's own A and codomain |
| BT5 | `hcom^{r′⇝s′}_{X_τ p̄ δ̄′}⟨ψ_g ↦ y. m′_g⟩(m)` | `τ @ δ̄` | `Ξᵉ ⊢_Σ δ̄′ = δ̄ : Δ_τ[p̄]`; `Ξ ⊢_j m ∷ τ @ δ̄′`; `Ξ, y : 𝕀, [ψ_g] ⊢_j m′_g ∷ τ @ δ̄′` for each g. And H1's two premises, over `Σ_{j−1}`: `m′_g[r′/y] = m` under `[ψ_g]`, and `m′_g = m′_{g′}` under `y : 𝕀, [ψ_g ∧ ψ_{g′}]` |
| BT6 | `fcoe^{r′⇝s′}_{z. X_τ p̄ δ̄′(z)}(m)` | `τ @ δ̄` | `Ξᵉ, z : 𝕀 ⊢_Σ δ̄′(z) : Δ_τ[p̄]`; `Ξ ⊢_j m ∷ τ @ δ̄′(r′)`; `Ξᵉ ⊢_Σ δ̄′(s′) = δ̄ : Δ_τ[p̄]` |

- `āᵉ` is the arguments at c′'s external fields. By S3 to S5 nothing else enters a field's type or a target index, and into a field's type only the earlier ones.
- An equation presupposes its sides, so `δ̄′ = δ̄ : Δ_τ[p̄]` says that `δ̄′` is typed.
- **A position's formation is a presupposition of the judgment, not a premise of a row**. Every position that a derivation from S8's root meets is formed, by induction [ARGUED]. At the root it is the constructor's own target, formed by S5 and weakened to the face's context (J9.w). At BT1 there is nothing to pass on (and Ψ′ and δ̄ are sides of its two equations). At a recursive argument of BT2 and BT3 it is c′'s own field, formed by S4 of the EARLIER constructor and substituted (J9); the bound `Ψ″ ≤ ℓ` is untouched by a substitution of terms. At BT4 it is a part of a formed position. At BT5, δ̄′ is a side of `δ̄′ = δ̄`, and for the tubes it is weakened (J9.w). At BT6, `δ̄′(z)` is typed by the first premise, and `δ̄′(r′)` is its instance (J9). A family of derivations over raw syntax that wants the formation as a premise may add it, as with `φ : 𝔽` (section 6, "Presuppositions").
- **Every premise that is not the judgment itself is about external terms and is judged over Σ, but for H1's two.** Its context keeps the hypotheses `[ξ_h]` and `[ψ]`: an index may fit only where the face's equation holds.
- **The typing at the root follows.** If `Ξ ⊢_j m ∷ (v̄ : Ψ′) ▷ τ @ δ̄` then `Ξ ⊢_{Σ_{j−1}} m : tm_ℓ(Π*(v̄ : Ψ′; X_τ p̄ δ̄))`, by induction: N2, N3, N5, H1 and P1 type each node at its own indices, and the premises carry it to the position's by congruence and J8's conversion [ARGUED]. The converse is the inversion above, and is not claimed.
- **With it, the fits that K7's clause on `mᴰ` needs are premises** [ARGUED]. At BT2, `q_{c′} ā⁺ : tm(P_τ ē_{c′}[p̄, āᵉ] (c′(p̄; ā)))`, and the last premise carries it to `P_τ δ̄`. BT1, BT3, BT4 and BT6 go the same way.
- **One thing is still owed: ᴰ respects equality.** "If m and m′ are boundary terms at one position and `m = m′` over `Σ_{j−1}`, then `mᴰ = m′ᴰ`." It is needed in two places. At BT5, `com` in the motive is formed only if the dependent tubes meet the dependent cap and one another, and H1's two premises say that of `m′_g` and m, not of `m′_gᴰ` and `mᴰ`. And `Meth_c` is a type only if `m_hᴰ = m_gᴰ` under `ξ_h ∧ ξ_g` (P4: the faces are one split), where S9 gives `m_h = m_g`. No row gives it: the table is unary, and a derivation of `m = m′` may pass through terms outside the grammar.
  - *CH have it* because their judgment is binary: Lemma 6.27, pp. 27-28, concludes an EQUALITY of the two dependent readings, by induction on Fig. 2's rules [IMAGE, two readers].
  - *Each equation that fires on a face has a dependent twin:* N4, the boundary of `Meth_{c′}`'s extension type; H5, `com`'s own ends and faces; N5's end, `coe`'s H5; β and η, themselves; Σ's equations, congruence. So for the equality that the kernel DECIDES the lemma is an induction on the run [ARGUED]. G1 to G8 have no twin in 19.2: with them in the stages, as until E-7, it would have been out of reach.
  - *The kernel decides each instance, with debug assertions alone*. In a build with debug assertions S11 types N7's form for every declaration, with κ a symbol. **So a theorem about declarations that such a build has checked and admitted may take this as a hypothesis beside S1 to S10:** "for each constructor, `Meth_c` is a type over `p̄`, `P̄` and the earlier methods". (One gap even there: a self-check that meets a limit in its own store says nothing, and the declaration is admitted undecided.) **A build without debug assertions decides it for no declaration.** A theorem about what such a build admits may not assume the hypothesis. It has to prove it from S1 to S10, and that is the lemma owed above. So here the check stood in for an unproved lemma of the theory as well as for the kernel's own code.
- **What the kernel does.** It types a face with its ordinary checker (`data.rs`, `check_boundaries`), which goes down the raw term. A point constructor is checked against the sort and indices asked (R9's premise is BT2's last). A field applied, a path constructor, an `hcom` and an `fcoe` are inferred, and the type inferred is compared with the type asked by a conversion that, at two data formers, compares sort, parameters and indices one by one, and at two Π types the domains and then the codomains. So where it accepts it has decided the premises above [READ `data.rs`, `check_con`, `conv.rs`; ARGUED]. It decides them in Ξ with 𝒟 in view, where the table asks them in `Ξᵉ` over Σ. That is the same, because the terms compared mention no recursive field and no constant of 𝒟 (`mentions`, `data.rs`), and the type of an `hcom` or `fcoe` in a face must be the former at the parameter variables, as written. On 32 programs made to part the table from the two checkers, none did [RUN].

## 18. Data: what a declaration adds

### 18.1 The stages

A face of a constructor mentions the sorts and the earlier constructors, so the constants come in stages. Whether 𝒟 is plain, and whether it is closed, is known from the start.

| stage | is |
|---|---|
| `Σ₀` | Σ with N1 and N5 |
| `Σ_j`, for the j-th constructor | `Σ_{j−1}` with that constructor (N2 or N3) and its equations N4 |
| `Σ + 𝒟` | the last `Σ_j` with N6, the eliminators (N7), G1 to G8 and E1 to E5 |

`hcom` and `coe` are there at every stage, at the new sorts as at every type (H4), with H5. What the stages leave to the end is every equation that COMPUTES them at a sort. So a model of stage j − 1, in which S8 and S9 are read for the j-th constructor, owes no Kan equation of the unfinished declaration.

### 18.2 The constants

Every constant is schematic in ū. Its instance at levels `ℓ̄` has `ℓ̄` put for ū throughout (Δ1's rule). **Bold** marks the arguments that the raw form keeps, as in section 8.

| # | constant | its form | arguments |
|---|---|---|---|
| N1 | the **former** of each sort | `X_σ{ū} : tm(Π*(Γ_P; Π*(Δ_σ; Type ℓ)))`. A constant at a TYPE (D16). So `X_σ{ℓ̄} p̄ δ̄` is an element of `tm(Type ℓ)`, that is, of `tp_ℓ` (T4) | **ℓ̄**; then ordinary application (P1) to **p̄**, **δ̄** |
| N2 | a **point constructor** | `c{ū} : (p̄ : Γ_P) ⇒ (x̄ : ⟦Φ⟧) ⇒ tm_ℓ(X_σ p̄ ē)`, written `c(p̄; x̄)`. In a raw term it is always applied to all its fields | ℓ̄, p̄, **x̄** |
| N3 | a **path constructor** | `c{ū} : (p̄ : Γ_P) ⇒ (x̄ : ⟦Φ⟧) ⇒ (ī : 𝕀) ⇒ tm_ℓ(X_σ p̄ ē)`, written `c(p̄)(x̄)(r̄)`. A constant at a FORM (J2 and J3 iterated). It may stand bare or partly applied | **ℓ̄**, **p̄**, **x̄**, **r̄** |
| N4 | its **boundary** | `c(p̄)(x̄)(r̄) = m_h[r̄/ī] : tm_ℓ(X_σ p̄ ē)` wherever `ξ_h[r̄/ī]` is true, for each face h | |
| N5 | **formal coercion between indices**, for each sort with `Δ_σ` not empty | `fcoe_σ{ū} : (p̄ : Γ_P) ⇒ (δ̄ : (z : 𝕀) ⇒ Δ_σ) ⇒ (r s : 𝕀) ⇒ (t : tm_ℓ(X_σ p̄ δ̄(r))) ⇒ {tm_ℓ(X_σ p̄ δ̄(s)) ∣ r = s ↪ t}`, an extent (J6). Written `fcoe^{r⇝s}_{z. X_σ p̄ δ̄(z)}(t)` | all kept: the raw form writes the whole line **z. X_σ{ℓ̄} p̄ δ̄(z)**, and **r**, **s**, **t** |
| N6 | **total-space coercion**, for each sort with `Δ_σ` not empty | `tcoe_σ{ū} : (p̄ : (z : 𝕀) ⇒ Γ_P) ⇒ (r s : 𝕀) ⇒ (δ̄ : Δ_σ[p̄(r)]) ⇒ (t : tm_ℓ(X_σ p̄(r) δ̄)) ⇒ {tm_ℓ(X_σ p̄(s) mcoe^{r⇝s}_{z.Δ_σ[p̄(z)]}(δ̄)) ∣ r = s ↪ t}`, an extent (J6). Written `tcoe^{r⇝s}_{z. X_σ p̄(z)}⟨δ̄⟩(t)` | all kept: the line **z. X_σ{ℓ̄} p̄(z)**, **r**, **s**, **δ̄**, **t** |
| N7 | the **eliminator** of each sort | 19.1. A constant at a TYPE (D16) | **ℓ̄**, **κ**; then ordinary application |

- In N2 and N3 the target indices `ē`, which S5 types over `ext(Φ)`, are read over all of `x̄`.
- `fcoe` and `tcoe` land in extents. As with `coe` (H5), the written forms above mean `out_s` of the constant's result: R11 and R12 add the two to R5's list. So `fcoe^{r⇝r}(t) = t` and `tcoe^{r⇝r}⟨δ̄⟩(t) = t`.
- N6's extent is well formed: where `r = s`, `p̄(s) = p̄(r)` (C4) and `mcoe^{r⇝s}(δ̄) = δ̄` (M4).
- **There is no constant `fhcom`.** "`fhcom`" in `kan-data.md`, `hits.md` and CH is `hcom` (H4) at a sort of a declaration that is not plain, where no equation computes it (G2).
- **The thesis puts a path constructor's boundary in its form:** `loop : ∏_{i:𝕀} {S¹ ∣ ∂i ↪ base}` ((6.4∗6), p. 140), with a silent projection. N3 with N4 has the same content (D21; Δ3).

## 19. Data: the eliminators

### 19.1 Motives, methods, the eliminator's type

Fix `p̄ : Γ_P`. κ is one more level parameter, the motives' level. It is any level: elimination into a larger universe is allowed.

| notion | definition |
|---|---|
| **motive type** of the sort τ | `Mot_τ := Π*(δ̄ : Δ_τ; Π(X_τ p̄ δ̄, x ↦ Type κ))`, a type at `ℓ ⊔ (κ + 1)`. A motive is a variable `P_τ : tm(Mot_τ)`, and `P_τ δ̄ t : tp_κ` |
| **hypothesis type** of a recursive field `x : (v̄ : Ψ) → X_τ ē′` | `Hyp(x) := Π*(v̄ : Ψ; P_τ ē′ (x v̄))`, a type at the ⊔ of Ψ's levels and κ |
| **`Φ⁺`**, fields with hypotheses | `⟦Φ⟧` with `(xᴰ : Hyp(x))` put directly after each recursive field x |
| **method type** of a point constructor | `Meth_c := Π*(x̄⁺ : Φ⁺; P_σ ē c(p̄; x̄))` |
| **method type** of a path constructor | `Meth_c := Π*(x̄⁺ : Φ⁺; Ext^{∣ī∣}_κ(ī ↦ P_σ ē c(p̄)(x̄)(ī); ξ_h ↦ m_hᴰ))`: ONE extension type (P4) over all the dimensions. Its faces have the constructor's own equations, and their terms are the dependent readings of the constructor's (19.2). With no face it is `Ext^{∣ī∣}_κ(…; )`, the type of cubes |
| its level | `Meth_c` is a type at the ⊔ of the levels of `Φ⁺`'s entries and κ (M3) |

`Meth_c` stands over `p̄`, all the motives `P̄`, and the methods `q_{c′}` of the EARLIER constructors, which `m_hᴰ` mentions.

**N7.** `elim_σ{ū, κ} : tm(Π*(Γ_P; Π*(P̄ : Mot; Π*(q̄ : Meth; Π*(δ̄ : Δ_σ; Π(X_σ p̄ δ̄, x ↦ P_σ δ̄ x))))))`. There is one eliminator for each sort. All take the same parameters, ALL the motives in the order of the sorts, and ALL the methods in the order of the constructors, whichever sorts those construct [RUN]. Below, `elim_σ(δ̄; t)` abbreviates `elim_σ{ℓ̄, κ} p̄ P̄ q̄ δ̄ t` for fixed `p̄`, `P̄`, `q̄`.

*Against the thesis.* `ind_{S¹} : ∏_{C:S¹→tp} ∏_{c_b:C(base)} ∏_{c_l:∏_{i:𝕀}{C(loop(i)) ∣ ∂i ↪ c_b}} ∏_{x:S¹} C(x)` ((6.4∗6), p. 140): the motive is a framework family into `tp`, and the method for `loop` a framework line into an extent. In AnTT every one of these products is the type former Π, the motive lands in a universe `Type κ`, and the method is an element of an extension type (D16). 19.4 gives the dictionary.

### 19.2 The dependent reading of a boundary term

`mᴰ` is defined by recursion on 17.3's grammar, over `p̄`, `P̄`, the earlier methods, `x̄⁺`, `ī` and the variables that B4 to B6 bind. If `Ξ ⊢_j m ∷ (v̄ : Ψ′) ▷ τ @ δ̄` (17.4) then `mᴰ : tm(Π*(v̄ : Ψ′; P_τ δ̄ (m v̄)))` (K7). It is CH Def. 6.24, pp. 26-27 (22.2 sets the six clauses beside the six rows).

| # | m | `mᴰ` |
|---|---|---|
| B1 | `x ā` | `xᴰ ā` |
| B2 | `c′(p̄; ā)` | `q_{c′} ā⁺`, where `ā⁺` is `ā` with the dependent reading of each argument at a recursive field put directly after it |
| B3 | `c′(p̄)(ā)(r̄)` | `(q_{c′} ā⁺) @ r̄`, one application (P4's `eapp`, through `out_s`) at all the dimensions |
| B4 | `lam(v ↦ m)` | `lam(v ↦ mᴰ)` |
| B5 | `hcom^{r′⇝s′}_{X_τ p̄ δ̄}⟨ψ_g ↦ y. m′_g⟩(m)` | `com^{r′⇝s′}_{w. P_τ δ̄ (hcom^{r′⇝w}_{X_τ p̄ δ̄}⟨ψ_g ↦ y. m′_g⟩(m))}⟨ψ_g ↦ y. m′_gᴰ⟩(mᴰ)`, tube by tube: `com` in the motive along the composite's own filler |
| B6 | `fcoe^{r′⇝s′}_{z. X_τ p̄ δ̄(z)}(m)` | `coe^{r′⇝s′}_{w. P_τ δ̄(w) (fcoe^{r′⇝w}_{z. X_τ p̄ δ̄(z)}(m))}(mᴰ)`: `coe` in the motive along the coercion's own filler |

*What the kernel writes* [READ] (the kernel's map, at this row). Where the rows substitute, the raw type that it derives for a method binds nothing: at B1 what stands for the field, and its hypothesis, are variables, applied to the arguments; at B2 and at B3 the method is applied to the arguments as they stand (`hits.md`, "External arguments are bound"). (The other spelling binds by a `let` at B1, where the computation rule's right side has a λ for a hypothesis, and at B3, an external argument that is no variable and the dependent reading of a recursive argument that c′'s faces mention.) By Δ2 the two spellings are equal.

### 19.3 The equations

`act(x)` is the hypothesis that the eliminator itself supplies for a recursive field `x : (v̄ : Ψ) → X_τ ē′`: `act(x) := lam*(v̄ ↦ elim_τ(ē′; x v̄))`. `x̄^{act}` is `x̄` with `act(x)` put directly after each recursive field.

| # | equation | holds at | the thesis |
|---|---|---|---|
| E1 | `elim_σ(ē; c(p̄; x̄)) = q_c x̄^{act}` | every point constructor | `ind_{S¹}(C, c_b, c_l, base) = c_b` ((6.4∗6)) |
| E2 | `elim_σ(ē; c(p̄)(x̄)(r̄)) = (q_c x̄^{act}) @ r̄` | every path constructor, at EVERY `r̄` | `ind_{S¹}(C, c_b, c_l, loop(i)) = c_l(i)` ((6.4∗6)) |
| E3 | `elim_σ(δ̄; hcom^{r⇝s}_{X_σ p̄ δ̄}⟨φ ↦ y.t⟩(b)) = com^{r⇝s}_{w. P_σ δ̄ (hcom^{r⇝w}_{X_σ p̄ δ̄}⟨φ ↦ y.t⟩(b))}⟨φ ↦ y. elim_σ(δ̄; t)⟩(elim_σ(δ̄; b))` | every sort of a declaration that is NOT plain | the last equation of (6.4∗6), and of (6.4∗5) for `bool` |
| E4 | `elim_σ(δ̄(s); fcoe^{r⇝s}_{z. X_σ p̄ δ̄(z)}(t)) = coe^{r⇝s}_{w. P_σ δ̄(w) (fcoe^{r⇝w}_{z. X_σ p̄ δ̄(z)}(t))}(elim_σ(δ̄(r); t))` | every sort with `Δ_σ` not empty | none: the thesis has no indexed type |
| E5 | `t = u`, for `t u : tm_ℓ(X_σ p̄)` | every sort of a declaration with no constructor and no index | none. After `sEmpty` of Gilbert, Cockx, Sozeau and Tabareau (POPL 2019, §3.3), where irrelevance is a sort; its results leave the Kan operations out (`../sources.md`) |

- **There is no other equation about an eliminator.** In particular none on `hcom` at a sort of a PLAIN declaration: the second equation of (6.4∗5) is not AnTT's there (D14). And none on `tcoe` or `coe` of a variable.
- **E5** is η for an empty type, for its own elements alone: an element in the context makes no other terms equal. By congruence `elim_σ(t) = elim_σ(u)`, and by η at Π and at records `¬ P` and records of such have any two elements equal. It holds in a model, where the type has no element, and adds no reduction. With an index E4 would compute on one side only. A term that is equal to its copy at a new variable of such a type need not be equal to one without it.
  *Why it can be decided* [ARGUED]. Nothing computes on an element of such a type: E1 and E2 have no constructor, the declaration is plain (no E3, G2 or G6; G1 has nothing to fire on), and G7 wants an index. So `hcom` there is stuck but for H5, `coe` is the identity (G3) or stuck, and every element is neutral. Read all these neutrals as one token: `elim_σ` has it for its head, functions and records reach it by their η, and to have the same normal form is an equivalence. Its premises are typings alone, so substitution keeps each instance.
- **E2 on a face.** Where `ξ_h[r̄]` holds, the left side is `elim_σ(ē; m_h)` by N4, and the right side is `m_hᴰ` at `x̄^{act}` by the boundary of the method's type (P4). So E2 forces `elim_σ(ē; m) = mᴰ[act(x)/xᴰ]` for the term m of each face. That equation is already derivable from E1, E3, E4 and E2 at EARLIER constructors, by induction on m. (At a function type it reads `lam*(v̄ ↦ elim(…; m v̄)) = mᴰ[act]`, by η.) It is CH's property ElimBnd (Def. 6.33, p. 31), which their Lemma 6.35, p. 32, proves in one induction with Lemma 6.34 [ARGUED for AnTT]. So E2 identifies nothing new. The kernel checks it for every declaration at admission (S11; `eliminators.md`, "The rule on a constructor with dimensions is typed as a cube"), with debug assertions alone.
- **E1 at the identity family** `Id` (parameters `A`, `a`; one index; `refl : Id A a a`) is J's exact computation rule on `refl` (D12). CH §7.6, p. 36: "The eliminator satisfies a β-rule for refl up to exact equality." CH's own family has TWO indices, and its `refl` takes a field. AnTT's built-in module `Prim` declares the based variant.
