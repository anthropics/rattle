# Proposition symbols and sealed constants

*The source is Gratzer, Sterling, Angiuli, Coquand and Birkedal, "Controlling unfolding in type theory" ([arXiv 2210.05420](https://arxiv.org/abs/2210.05420); the copy read was built 2025-10-13), here "the paper". This file is the kernel's part: the paper's core calculus TT_P (its §3.1, §4.1, §4.2). The surface syntax that elaborates to it: `docs/elaborator/s4-bidirectional-rules.md` §4.14. `theory.md` has the same rules on annotated terms (C9, C10, Δ6, Δ7, D25; a reference: R5).*

**What the paper asks for, and what AnTT already has.** TT_P is Martin-Löf type theory with a bounded meet semilattice P of *proposition symbols*, contexts `Γ, p`, the product `{p} A` and the extension type `{A ∣ p ↪ a}`. A signature over it has two kinds of declaration: `prop`, which adds a symbol, and `const x : A`, which adds a constant. An opaque definition ϑ with body M is `prop Υϑ` and `const ϑ : {A ∣ Υϑ ↪ M}`. AnTT has the contexts (`Γ, [φ]`), `∧` and `⊤`, the product (`[φ] → A`, `λ[φ]. t`, `t *`) and the extension type (`A [φ ↦ u]`, `in_s`, `out_s`: `cubical.md`, "The judgmental layer"). This file adds the two declarations and nothing else: no type former, no term former but the symbol, no rule of equality. It also says how a reference to a constant of the second kind is READ: as an abbreviation. (One part, "A sealed native operation", adds an equation OUTSIDE the theory, under a native extension's flag. All else in this file is said of a table in which no operation is bound to a sealed constant.)

**The symbol.** One more kind of entry in the table of definitions, the paper's `prop p ≤ q`, and one more atom of the cofibration language (`cubical.md`, "The interval and the cofibration language"), `φ ::= … | Υ p`:

```
p is a new name     ψ is written with symbols, ⊤ and ∧ alone, each symbol declared already
──────────────────────────────────────────────────────────────────────────────────────────
the table gains   symbol p ≤ ψ

symbol p ≤ ψ is in the table                    symbol p ≤ ψ is in the table
────────────────────────────                    ────────────────────────────
Γ ⊢ Υ p : 𝔽                                     Υ p ≤ ψ        whatever entails Υ p entails ψ
```

*(With a symbol `Υ c` for every admitted definition `c` and no order, "p ≤ q" would be written as the conjunction `Υ c ∧ q`, so that a face would grow with the depth of opaque on opaque.)*

- **The declaration.** `ψ` is the symbol's *bound*. `symbol p` is `symbol p ≤ ⊤`. The entry has no level parameters, no type and no body. Its name is a name of the table like a definition's, so a second entry of that name, of whatever kind, is refused (`DuplicateDefinition`): a symbol has one declaration and one bound, for good.
- **What is checked at its admission,** in this order, on trust too, and nothing else: the scope pass on `ψ` (each name after `Υ` is a symbol that is declared already: the next bullet); then the shape rule's grammar, on the text, `ψ ::= Υ q | ⊤ | ψ ∧ ψ` (`InvalidSeal`). A `ψ` that passes both is a cofibration.
- **After `Υ` stands a declared symbol's name and nothing else.** A definition has no symbol, nor has a sealed constant, a data type or a record (`ExpectedCofibration` for an entry of the table of definitions that is no symbol; `UnknownDefinition` for what is not admitted; the core format says `UnboundName` for a name that it does not find among the definitions). And a symbol's bare name is no term, not even where a cofibration is wanted (`ExpectedCofibration`).
- It is *a cofibration variable that no binder binds*. Everything that `cubical.md` says of `α` as an atom holds of it, but for the order: it is an atom of a clause; a conjunction `θ` entails it exactly when some atom that `θ` assumes is it or entails it; the disjunction property and its generic-point argument read as they stand, a point now giving each symbol a truth value too, in a way that respects the order.
- **The order** is the reflexive and transitive closure of the declarations' steps, `Υ p ≤ Υ q` for each `q` in `p`'s bound. It is well founded, since a bound names only symbols declared before it. So it is a partial order, and `Υ p` and `Υ q` are equal cofibrations exactly when `p` and `q` are one entry. As cofibrations `Υ p ∧ ψ` is `Υ p`, and `Υ p ∨ ψ` is `ψ`.
- **It holds wherever a symbol is assumed:** under a hypothesis `[φ]`, in a system's face, in a tube's face, under `∨` in each disjunct. "Under `ψ`" means, throughout this file, under `ψ` with what it entails.
- It has no proof constant and no equation. So `Υ p` is true only under a hypothesis that entails it, and it is never false: no set of symbols is inconsistent, and no position is dead on account of symbols. The order changes none of that: it gives no symbol a proof, and refutes none.
- No substitution touches it, of a term, a dimension, a cofibration or a level. It takes no level arguments.
- It is only a name with a bound. What gives it a meaning is the sealed constants in whose types it stands.
- It stands wherever a cofibration may: in `[φ]`, `λ[φ].`, a system's face, a tube's face, a subtype's face, as the argument of a function over 𝔽, under `∧` and `∨`. The exceptions are those that `α` has. A face of an extension type is built from its own dimensions alone (`ExtBoundaryScope`; an application carries no boundary), a face of a constructor is one equation over the constructor's own dimensions, and the face of a tube inside a constructor's face is built from `⊤`, `⊥`, `∧`, `∨` and equations of dimensions (`theory-data.md`, B5; both `InvalidSignature`). As a term it is refused like any cofibration (`IllSorted`; as an argument where a term is wanted, `ExpectedCofibration`).
- *The walk* (`interface.md`; `raw-terms.md`) holds the second rule's premise, also in dead positions and on trust.
- *What is read.* An item that mentions `Υ p` reads `p`'s interface, which covers its bound. One that ASSUMES `Υ p` reads the interface of every symbol that `Υ p` entails. So an item that leaned on the order is checked again when a declaration that gave it moves.
- Terms and faces do not grow with the depth of one abstract definition that unfolds another.

**The sealed constant.** One more kind of entry in the table of definitions, with a type and no body:

```
f is a new name     · ⊢ A [ψ ↦ u] sort     ψ is written with symbols, ⊤ and ∧ alone
────────────────────────────────────────────────────────────────────────────────────   (under level parameters ᾱ, rigid)
the table gains   sealed f {ᾱ} : A [ψ ↦ u]
```

- The second premise is the subtype's formation rule in the empty context: `· ⊢ A type or pretype`, `· ⊢ ψ : 𝔽`, `[ψ] ⊢ u ⇐ A`. So **`A` is well formed with no symbol assumed**, and only `u` is checked under `ψ`. (A pretype, with the subtype's own rule, `cubical.md`. So a definition at `(i : 𝕀) → A` or `[φ] → A` can be sealed, and a constant can be closed over dimensions and proofs.) (The paper: the unfoldings hold "within the definition of ϑ, but still not within its type", §2.4.)
- The third premise is *the shape rule*. It is a condition on the text of the declared type, which must be a `Sub` as written, not only convertible to one: `ψ ::= Υ p | ⊤ | ψ ∧ ψ`. An equation, `⊥`, `∨` and anything else in `ψ` are refused, and so is a declared type of another form (`InvalidSeal`). It is asked on trust too.
- **Nothing unfolds the constant.** Write `𝐟` for the constant that the table has gained, of type `A [ψ ↦ u]`. It is a neutral term with no variable in it, and it has no equation of its own. As neutrals, `𝐟 {ℓ̄}` and `𝐟 {ℓ̄′}` are equal when the level arguments are (the variable rule).
- A native extension's operation may be bound to it: "A sealed native operation", below.
- *An open native operation's body should go through no seal* (argued; for a sealed operation's term the like is run: "A term that does not compute under its own face", below). The trust is that the checked body computes to the extension's answer. A body that goes through a sealed constant is stuck where that constant's face does not hold, and computes to no value. There `o 2 3` is the answer and `o`'s unfolded body at `2 3` is not, so equality is no congruence. A checker that trusts the extension does not see it.

**A reference to a sealed constant**. No text writes `𝐟`. The reference `f {ℓ̄}` abbreviates `out_s` of it. *(A reference is not `out_s 𝐟{ℓ̄} ⟨ψ ↦ u[ℓ̄/ᾱ]⟩` with a face and a term read from the table. No `out_s` carries them: they are those of its operand's type, here the declared type of `𝐟`, which the table holds.)*

```
sealed f {ᾱ} : A [ψ ↦ u] is in the table     |ℓ̄| = |ᾱ|, each ℓᵢ well scoped
──────────────────────────────────────────────────────────────────────────────      f {ℓ̄}  is  out_s 𝐟{ℓ̄}
Γ ⊢ f {ℓ̄} ⇒ A[ℓ̄/ᾱ]
```

- **There is no rule for it but the subtype's own.** The conclusion above is `out_s`'s rule at `𝐟`. Where the context entails `ψ`, `f {ℓ̄} ≡ u[ℓ̄/ᾱ]`. Elsewhere it is neutral: a stuck `out_s` of a neutral. Two references are equal as neutrals when they name one constant at equal level arguments. Conversion does not compare `u`: the name and the level arguments fix it, and to compare it under `ψ` could open what the seal hides. Two sealed constants with convertible `u` are equal where their faces hold, and nowhere else.
- **Nothing is checked at a mention but the level arguments.** The one premise of `out_s` is that its operand is in a subtype, and `𝐟`'s type is the table's entry. That `u` has the type `A` under `ψ` was checked when `f` was admitted, in the empty context, and it stays so in every context and at all level arguments (weakening; substitution for `ᾱ`).
- **Nothing of `u` is read at a mention**, not even the interfaces of the definitions that it names. Only where `ψ` holds is `u` looked at.
- **Where `ψ` holds, a folded reference that was made there is looked through together with `u`**, when `u` is a folded call: the layer beneath `f ā` is what the body of the definition that `u` calls gives at `ā`. (A reference that was made where it is stuck, and is forced where `ψ` holds, becomes `u ā`, folded.) This is a matter of evaluation order alone. Otherwise a reference would be two folded layers over one spine, and conversion, which tries the arguments of two folded calls of one head a bounded number of times on a path, would spend two attempts on each reference.
- **A stuck reference is read back, and printed, as the reference**: `f {ℓ̄}`, applied to whatever it was applied to.
- **The constant is still there for whoever wants it**: `in_s (f {ℓ̄}) : (A [ψ ↦ u])[ℓ̄/ᾱ]`, and by η at the subtype that IS `𝐟 {ℓ̄}`. So under `ψ`, `in_s f ≡ in_s u`.
- **What can no longer be written.** `out_s f` is refused: `f` has the type `A`, not the subtype `A [ψ ↦ u]` (`TypeMismatch`; unless `A` is itself a subtype). A bare `f` where an element of `A [ψ ↦ u]` is wanted is refused for the same reason.
- **It is how AnTT already reads its own constants that land in a subtype.** `coe`, `hcom`, `@` and the rest are written plainly and read as `out_s` of the constant's result (`theory.md`, R5; `cubical.md`: `hcom`'s inferred type is `A` itself, "rather than a subtype"). cooltt's `SubOut` carries nothing either, and takes the face and the partial element from the type of the neutral (`src/core/SyntaxData.ml:36`, `src/core/Semantics.ml:1252-1253`, read). *(A written `out_s`, and `@`, go as cooltt's do: the term carries neither, and the evaluator takes the face and the partial element from the type of the neutral: `extension-types.md` §12.)* Here the principal is a name, and the table has its type. *The precedent is weaker than it looks:* in every case of R5 but `@` the face and the term of the `out_s` are computed from what the raw term itself writes (`hcom`'s tubes). Here they come from the table.
- **Where it stands to the rule** that a term is fundamentally only an object that can be understood in the presence of its type. The rule is stated of introductions that carry their type's data. A reference to a sealed constant is an elimination whose data is not in the term, as `@` and `out_s` are (`extension-types.md` §12). It is kept for now.

**A sealed native operation** *(Outside the theory, as every native operation is: `theory.md`, Δ5.)* Native `+` and `*` should not recurse, even if `x + 1 = suc x` by `refl` then fails and needs a different proof. That a seal is the way to it, and the rule below, are ours. A native extension's operation may be bound to a sealed constant. What is asked of a bound definition's type is asked of `A`, the type of a reference, as it is written: `k ≥ 1` arrows from types that carry literals. (An entry of a listed name that has not that shape cannot be bound, and a session with the extension on refuses to start: the fault is the extension's module's. So is it if the entry has the shape with another `k` or `R` than the operation's own: only the answer's sort is checked.) *Bound* goes by name: the extension lists the names of its operations, and a session that has the extension on binds each to the table's entry of that name (the `nat` extension's list is `OPS` in `crates/antt-native/src/nat.rs`). In such a session there is then one more equation:

