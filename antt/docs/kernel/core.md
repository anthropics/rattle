# Core calculus

*Judgments, raw syntax (including the judgmental layer of binder sorts, pretypes and splits whose rules are in `cubical.md`), Π and records, extension types, universes and levels (including the level of a data type), and the list of what is definitional. Pointed at from the entry document's paragraph "Core calculus". The theory whose annotated terms these raw terms are read as, written out after Sterling's thesis, is `theory.md`.*

**Contexts and judgments.** `Ψ; θ; Γ` as in ABCFHL (§2.2–2.4): interval variables, a cofibration context, typed variables — with binders of sort 𝕀, 𝔽 and `[φ]` living in `Γ` as in Sterling–Angiuli's framework, and `θ` always one consistent *conjunction* (a union-find plus assumed cofibration variables and proposition symbols) because a disjunctive hypothesis is split when assumed (`cubical.md`). Judgments: `Ψ ⊢ r : 𝕀`; `Ψ ⊢ ψ cof`; `Ψ; φ ⊢ ψ` (entailment, decidable); `Γ ⊢ A : Type ℓ`; `Γ ⊢ K sort` (K is a Kan type at some level, a pretype, or one of the three binder sorts: `cubical.md`, "The judgmental layer"); `Γ ⊢ t : A`; the two conversions; `Γ ⊢ [ψ₁ ↦ t₁, …, ψₙ ↦ tₙ] : A sys` (`cubical.md`); `Γ ⊢ S sig` (`signatures.md`). `Γ ⊢ t : A [ψ ↦ u]` abbreviates "`Γ ⊢ t : A` and `Γ, ψ ⊢ t ≡ u : A`" — notation, not a type former. Under cofibration hypotheses that cannot hold together every judgment holds, on raw terms of the grammar (Angiuli's thesis, App. B; `cubical.md`, "Dead positions"). **In the annotated theory only Kan types are types.** What this file and the kernel's messages call a *pretype* is a judgment form of Sterling's framework, with no level, and the one raw `(x : A) → B` stands for two function spaces (`theory.md`, sections 6 and 9).

**Raw syntax** (kernel input; one de Bruijn index space for all variables — term, interval, cofibration and proof binders alike; the Rust term type additionally has a `Meta` variant so that the elaborator can share the evaluator — the walk at every door refuses it, and `check` types one only in an elaborator's own task, once it is solved):

```
levels      ℓ ::= n | α + n | ℓ ⊔ ℓ        -- α a level parameter of the enclosing definition; (c)
dimensions  r,s ::= 0 | 1 | i
cofibs      φ ::= r = s | φ ∧ φ | φ ∨ φ | ⊥ | ⊤ | α | Υ c      -- α a cofibration variable; (a). Υ c the proposition symbol that `symbol c ≤ ψ` declares (sealed.md). ∀i.φ is the solver's operation, not a term (cubical.md)
sorts       𝕀 | 𝔽 | [φ]                      -- binder sorts, not types (cubical.md)
systems     σ ::= [φ₁ ↦ t₁ | …]    tubes  τ ::= ⟨φ₁ ↦ j.t₁ | …⟩       -- n ≥ 0 components
pretypes  K ::= A | (i : 𝕀) → K | (α : 𝔽) → K | [φ] → K | (x : K) → K | K [φ ↦ t] | [φ₁ ↦ K₁ | …] | let x : K = t in K   -- judgment forms of the framework: theory.md §6
terms  t,u,A,B ::= x | c{ℓ̄} | let x : K = t in u | the K t | Type ℓ
     | (x : A) → B | λx. t | t u                                       -- also λi, λα, λ*, applied
     | record types and literals with named fields, projections t.f    -- structural; surface Σ = fields 0,1,2,…
     | R{ℓ̄} p̄                                                            -- a declared (nominal) record type
     | Ext (ī). A [φ₁ ↦ u₁ | …] | ⟨ī⟩ t | e @ r̄                     -- extension types (extension-types.md); PathP (i.A) t u spells the unary instance; (i : 𝕀) → A is a pretype, Ext (i). A [] the type of lines
     | in_s t | out_s t | [φ₁ ↦ t₁ | … | φₙ ↦ tₙ]                          -- subtype intro/elim; split
     | coe r s (i. A) t | hcom r s A τ t                            -- com is not a kernel term: cubical.md defines it as hcom of coe, and the elaborator lowers the written form
     | V r A B e | vin r A B e t u | vproj r A B e t                    -- universe.md
     | box r s A ⟨φ₁ ↦ (j.B₁) u₁ | …⟩ t | cap r s A τ t       -- hcom at Type ℓ is itself the formal composite type
