# Notation

Each operator and symbol of the library, with its code if it is a statement, how tightly it binds, the term of Lean's for which it stands, and its module.
On a header's line an operator has `◌` for each argument: `◌≤◌`, `⟦◌⟧`. Brackets that take a list go on to six entries, and each number of entries is a name of its own: `｛◌，◌｝ᶠ`, `｛◌，◌，◌｝ᶠ`. The wide comma only separates the entries of a bracket.

Some texts that AnTT accepts mean another thing than in Lean: `closure s ᶜ`, `ℝ# (1 / 2)`, `M →ₗ⟨ R ⟩ N → P`. [`GUIDE.md`](GUIDE.md) says what to write, under "How to read a statement".

## The language, and names that are symbols

| Write | Binds | Lean |
|---|---|---|
| `A → B` | loosest, right | `A → B`; `(x : A) → B x` is `∀ x, B x` |
| `A × B` | tighter than `∨₁`, looser than `¬` | `A ∧ B`, `A × B`; `(x : A) × B x` is a pair with its proof or value |
| `¬ A` | 3 | `¬ A` |
| `∃ λ x. P x` |  | `∃ x, P x` |
| `∥ A ∥₁` |  | `Nonempty A`, with `∣ a ∣₁` for its proof |
| `Ω` |  | `Prop` |
| `ℕ` |  | `Nat`; `ℕ# 2` tells a numeral its type |
| `ℤ` |  | `Int` |
| `⇑ x` |  | into a type synonym or an arrow |
| `⇓ x` |  | out of it |

## Base

| Write | Code | Binds | Lean | Module |
|---|---|---|---|---|
| `#' n` |  |  | `OfNat.ofNat n` | `Base.Notation` |
| `- a` |  | 75 right | `Neg.neg a` | `Base.Notation` |
| `Acc r x` | `Accᵖ r x` |  | `Acc r x` | `Base.Primitives` |
| `Nonempty α` | `Nonemptyᵖ α` |  | `Nonempty α` | `Base.Logic` |
| `insert a s` |  |  | `Insert.insert a s` | `Base.Notation` |
| `int_cast a` |  |  | `IntCast.intCast a` | `Base.Notation` |
| `max a b` |  |  | `Max.max a b` | `Base.Notation` |
| `min a b` |  |  | `Min.min a b` | `Base.Notation` |
| `nat_cast a` |  |  | `NatCast.natCast a` | `Base.Notation` |
| `¬ᵖ p` |  | 40 | `Not p` | `Base.Logic` |
| `↥₁ a` |  | 1000 right | here: `↥₁◌ ⦃d⦄ s = d.sort s` | `Base.Notation` |
| `↥ a` |  | 1000 right | `↥a` | `Base.Notation` |
| `∀ᵖ p` |  |  | `∀ x, p x` | `Base.Logic` |
| `∃ᵖ p` |  |  | `Exists p` | `Base.Logic` |
| `∅` |  |  | `EmptyCollection.emptyCollection` | `Base.Notation` |
| `⊤ᵖ` |  |  | `True` | `Base.Logic` |
| `⊥ᵖ` |  |  | `False` | `Base.Logic` |
| `a % b` |  | 70 left | `HMod.hMod a b` | `Base.Notation` |
| `hp & hq` |  | 35 right | here: `hp & hq = El-and.1 (hp, hq)` | `Base.Solve` |
| `a * b` |  | 70 left | `HMul.hMul a b` | `Base.Notation` |
| `a *⟬ i ⟭ b` |  | 70 left | here: `a *⟬ i ⟭ b = ◌*◌ ⦃i = i⦄ a b` | `Base.Given` |
| `a ++ b` |  | 65 left | `HAppend.hAppend a b` | `Base.Notation` |
| `a +ᵥ b` |  | 65 right | `HVAdd.hVAdd a b` | `Base.Notation` |
| `a +ᵥ⟬ i ⟭ b` |  | 65 right | here: `a +ᵥ⟬ i ⟭ b = ◌+ᵥ◌ ⦃i = i⦄ a b` | `Base.Given` |
| `a + b` |  | 65 left | `HAdd.hAdd a b` | `Base.Notation` |
| `a +⟬ i ⟭ b` |  | 65 left | here: `a +⟬ i ⟭ b = ◌+◌ ⦃i = i⦄ a b` | `Base.Given` |
| `a - b` |  | 65 left | `HSub.hSub a b` | `Base.Notation` |
| `a -⟬ i ⟭ b` |  | 65 left | here: `a -⟬ i ⟭ b = ◌-◌ ⦃i = i⦄ a b` | `Base.Given` |
| `a / b` |  | 70 left | `HDiv.hDiv a b` | `Base.Notation` |
| `a /⟬ i ⟭ b` |  | 70 left | here: `a /⟬ i ⟭ b = ◌/◌ ⦃i = i⦄ a b` | `Base.Given` |
| `a <∎⟨ p ⟩` |  | 3 | here: `a <∎⟨ p ⟩ = p` | `Base.Lemmas` |
| `a <≡⟨ p ⟩ q` |  | 2 right | here: `a <≡⟨ p ⟩ q = lt_of_lt_of_eq p q` | `Base.Lemmas` |
| `a < b` | `a <ᵖ b` | 50 | `a < b` | `Base.Notation` |
| `a <⟬ i ⟭ b` | `a <ᵖ⟬ i ⟭ b` | 50 | here: `a <⟬ i ⟭ b = ◌<◌ ⦃i = i⦄ a b` | `Base.Given` |
| `a > b` | `a >ᵖ b` | 50 | `a > b` | `Base.Notation` |
| `x ^ₙ n` |  | 80 right | `HPow.hPow x n` at `Nat` | `Base.Notation` |
| `x ^ n` |  | 80 right | `HPow.hPow x n` | `Base.Notation` |
| `a ^⟬ i ⟭ b` |  | 80 right | here: `a ^⟬ i ⟭ b = ◌^◌ ⦃i = i⦄ a b` | `Base.Given` |
| `a • b` |  | 73 right | `HSMul.hSMul a b` | `Base.Notation` |
| `a •⟬ i ⟭ b` |  | 73 right | here: `a •⟬ i ⟭ b = ◌•◌ ⦃i = i⦄ a b` | `Base.Given` |
| `a ⁻¹` |  | 1024 left | `Inv.inv a` | `Base.Notation` |
| `p →ᵖ q` |  | 25 right | `p → q` | `Base.Logic` |
| `a ∈ s` | `a ∈ᵖ s` | 50 | `Membership.mem s a` | `Base.Notation` |
| `a ∈⟬ i ⟭ b` | `a ∈ᵖ⟬ i ⟭ b` | 50 | here: `a ∈⟬ i ⟭ b = ◌∈◌ ⦃i = i⦄ a b` | `Base.Given` |
| `a ∉ s` | `a ∉ᵖ s` | 50 | `¬ Membership.mem s a` | `Base.Notation` |
| `a ∖ b` |  | 70 | `SDiff.sdiff a b` | `Base.Notation` |
| `a ∣ b` | `a ∣ᵖ b` | 50 | `a ∣ b` | `Base.Notation` |
| `a ∣⟬ i ⟭ b` | `a ∣ᵖ⟬ i ⟭ b` | 50 | here: `a ∣⟬ i ⟭ b = ◌∣◌ ⦃i = i⦄ a b` | `Base.Given` |
| `p ∧ᵖ q` |  | 35 right | `And p q` | `Base.Logic` |
| `p ∨ᵖ q` |  | 30 right | `Or p q` | `Base.Logic` |
| `a ∩ b` |  | 70 left | `Inter.inter a b` | `Base.Notation` |
| `a ∩⟬ i ⟭ b` |  | 70 left | here: `a ∩⟬ i ⟭ b = ◌∩◌ ⦃i = i⦄ a b` | `Base.Given` |
| `a ∪ b` |  | 65 left | `Union.union a b` | `Base.Notation` |
| `a ∪⟬ i ⟭ b` |  | 65 left | here: `a ∪⟬ i ⟭ b = ◌∪◌ ⦃i = i⦄ a b` | `Base.Given` |
| `a ≐ b` |  | 4 | here: `a ≐ b = El (a ≡ᵖ b)` | `Base.Logic` |
| `a ≡<⟨ p ⟩ q` |  | 2 right | here: `a ≡<⟨ p ⟩ q = lt_of_eq_of_lt p q` | `Base.Lemmas` |
| `a ≡≤⟨ p ⟩ q` |  | 2 right | here: `a ≡≤⟨ p ⟩ q = le_of_eq_of_le p q` | `Base.Lemmas` |
| `a ≢ b` | `a ≢ᵖ b` | 4; the code 50 | `Ne a b` | `Base.Notation` |
| `a ≤∎⟨ p ⟩` |  | 3 | here: `a ≤∎⟨ p ⟩ = p` | `Base.Lemmas` |
| `a ≤≡⟨ p ⟩ q` |  | 2 right | here: `a ≤≡⟨ p ⟩ q = le_of_le_of_eq p q` | `Base.Lemmas` |
| `a ≤ b` | `a ≤ᵖ b` | 50 | `a ≤ b` | `Base.Notation` |
| `a ≤⟬ i ⟭ b` | `a ≤ᵖ⟬ i ⟭ b` | 50 | here: `a ≤⟬ i ⟭ b = ◌≤◌ ⦃i = i⦄ a b` | `Base.Given` |
| `a ≥ b` | `a ≥ᵖ b` | 50 | `a ≥ b` | `Base.Notation` |
| `a ≭ b` |  | 4 | here: `a ≭ b = El (¬ᵖ (a ≡ᵖ b))` | `Base.Logic` |
| `a ⊂ₗ b` | `a ⊂ₗᵖ b` | 50 | `SSubset a b` | `Base.Notation` |
| `a ⊆ₗ b` | `a ⊆ₗᵖ b` | 50 | `Subset a b` | `Base.Notation` |
| `a ⊓ b` |  | 69 left | `Min.min a b` | `Base.Notation` |
| `a ⊓⟬ i ⟭ b` |  | 69 left | here: `a ⊓⟬ i ⟭ b = ◌⊓◌ ⦃i = i⦄ a b` | `Base.Given` |
| `a ⊔ b` |  | 68 left | `Max.max a b` | `Base.Notation` |
| `a ⊔⟬ i ⟭ b` |  | 68 left | here: `a ⊔⟬ i ⟭ b = ◌⊔◌ ⦃i = i⦄ a b` | `Base.Given` |
| `p ⟺ q` |  | 0 | here: `p ⟺ q = El (p ↔ᵖ q)` | `Base.Logic` |
| `h ⬝₀` |  | 200 left | here: `h ⬝₀ = (El-and.0 h).0` | `Base.Steps` |
| `h ⬝₁` |  | 200 left | here: `h ⬝₁ = (El-and.0 h).1` | `Base.Steps` |
| `h ⬝ x` |  | 200 left | here: `h ⬝ x = El-all.0 h x` | `Base.Steps` |
| `⟦ a ⟧` |  |  | `⇑a` | `Base.Notation` |
| `⟨ a ⟩` |  |  | here: `⟨◌⟩ α ⦃c⦄ = record { carrier = α; coded = c }` | `Base.Codes` |
| `⟪ A ⟫` |  |  | here: `⟪ A ⟫ = truth (lem ∥ A ∥₁ squash₁)` | `Base.Prop` |
| `｛ a ｝` |  |  | `Singleton.singleton a` | `Base.Notation` |
| `𝟘` |  |  | `OfNat.ofNat 0` | `Base.Notation` |
| `𝟙` |  |  | `OfNat.ofNat 1` | `Base.Notation` |

## AnTT's std

| Write | Code | Binds | Lean | Module |
|---|---|---|---|---|
| `p ↔ q` | `p ↔ᵖ q` | 0; the code 20 | `Iff p q` | `std.Logic` |
| `x ∎` |  | 3 | here: `x ∎ = refl` | `std.Path` |
| `a ∙ b` |  | 30 right | `Eq.trans a b` | `std.Path` |
| `a ∨₁ b` |  | 1 right | `A ∨ B` | `std.Logic` |
| `a ∷ b` |  | 67 right | `List.cons a b` | `std.List` |
| `a ≃ b` |  | 0 | `Equiv a b` | `std.Equiv` |
| `a ≡ b` | `a ≡ᵖ b` | 4; the code 50 | `Eq a b` | `std.Path` |
| `x ≡⟨ p ⟩ q` |  | 2 right | here: `x ≡⟨ p ⟩ q = p ∙ q` | `std.Path` |
| `a ⊎ b` |  | 1 right | `Sum a b` | `std.Logic` |

## Core

| Write | Code | Binds | Lean | Module |
|---|---|---|---|---|
| `classical` |  |  | `Classical.propDecidable` | `Core.Classical` |
| `classical_eq` |  |  | `Classical.decEq` | `Core.Classical` |
| `classical_pred` |  |  | `Classical.decPred` | `Core.Classical` |
| `classical_rel` |  |  | `Classical.decRel` | `Core.Classical` |
| `diteᶜ c t e` |  |  | `dite c (Classical.propDecidable c) t e` | `Core.Classical` |
| `ifᶜ c then t else e` |  | 0 right | `ite c (Classical.propDecidable c) t e` | `Core.Classical` |
| `if c then t else e` |  | 0 right | `ite c t e` | `Core.Prelude` |
| `pure⟨ i ⟩ a` |  |  | `Pure.pure i a` | `Core.Prelude` |
| `a != b` |  | 50 | `bne a b` | `Core.Core` |
| `a &&& b` |  | 60 left | `HAnd.hAnd a b` | `Core.Prelude` |
| `a *⟨ i ⟩ b` |  | 70 left | `HMul.hMul a b` | `Core.Prelude` |
| `a +⟨ i ⟩ b` |  | 65 left | `HAdd.hAdd a b` | `Core.Prelude` |
| `f <$> x` |  | 100 right | `Functor.map f x` | `Core.Prelude` |
| `f <$>⟨ i ⟩ x` |  | 100 right | `Functor.map f x` | `Core.Prelude` |
| `l₁ <+: l₂` | `l₁ <+:ᵖ l₂` | 50 | `List.IsPrefix l₁ l₂` | `Core.Data.List.Basic` |
| `l₁ <+ l₂` | `l₁ <+ᵖ l₂` | 50 | `List.Sublist l₁ l₂` | `Core.Data.List.Basic` |
| `l₁ <:+: l₂` | `l₁ <:+:ᵖ l₂` | 50 | `List.IsInfix l₁ l₂` | `Core.Data.List.Basic` |
| `l₁ <:+ l₂` | `l₁ <:+ᵖ l₂` | 50 | `List.IsSuffix l₁ l₂` | `Core.Data.List.Basic` |
| `a <<< b` |  | 75 left | `HShiftLeft.hShiftLeft a b` | `Core.Prelude` |
| `a == b` |  | 50 | `BEq.beq a b` | `Core.Prelude` |
| `x >>= f` |  | 55 left | `Bind.bind x f` | `Core.Prelude` |
| `x >>=⟨ i ⟩ f` |  | 55 left | `Bind.bind i x f` | `Core.Prelude` |
| `a >>> b` |  | 75 left | `HShiftRight.hShiftRight a b` | `Core.Prelude` |
| `a ^^^ b` |  | 58 left | `HXor.hXor a b` | `Core.Prelude` |
| `a ^^ b` |  | 33 left | `Bool.xor a b` | `Core.Data.Bool` |
| `a \|\|\| b` |  | 55 left | `HOr.hOr a b` | `Core.Prelude` |
| `l₁ ~ l₂` | `l₁ ~ᵖ l₂` | 50 | `List.Perm l₁ l₂` | `Core.Data.List.Basic` |
| `m ×10⁻ e` |  | 90 | `OfScientific.ofScientific m true e` | `Core.Data.OfScientific.Basic` |
| `a •⟨ i ⟩ b` |  | 73 right | `HSMul.hSMul a b` | `Core.Prelude` |
| `f ∘ g` |  | 90 right | `Function.comp f g` | `Core.Prelude` |
| `a ≈ b` | `a ≈ᵖ b` | 50 | `HasEquiv.Equiv a b` | `Core.Core` |
| `a ≍ b` | `a ≍ᵖ b` | 4; the code 50 | `HEq a b` | `Core.Prelude` |
| `s ⊂ t` | `s ⊂ᵖ t` | 50 | `s ⊂ t`: `s < t` on sets, `s ⊂ₗ t` on multisets | `Core.Prelude` |
| `s ⊃ t` | `s ⊃ᵖ t` | 50 | `s ⊃ t`, which is `t ⊂ s` | `Core.Prelude` |
| `s ⊆ t` | `s ⊆ᵖ t` | 50 | `s ⊆ t`: `s ≤ t` on sets, `s ⊆ₗ t` on lists and multisets | `Core.Prelude` |
| `s ⊇ t` | `s ⊇ᵖ t` | 50 | `s ⊇ t`, which is `t ⊆ s` | `Core.Prelude` |
| `l ⟬ i ⟭' h` |  | 1024 left | `GetElem.getElem l i h` | `Core.GetElem` |
| `l ⟬ i ⟭?` |  | 1024 left | `GetElem?.getElem? l i` | `Core.GetElem` |
| `a ⟬ i ⟭ᵃ' h` |  | 1024 left | `GetElem.getElem a i h` | `Core.GetElem` |
| `a ⟬ i ⟭ᵃ?` |  | 1024 left | `GetElem?.getElem? a i` | `Core.GetElem` |
| `⟮ a ∶ p ， h ⟯` |  |  | `Subtype.mk p a h` | `Core.Prelude` |
| `⟮ a ， h ⟯` |  |  | `Subtype.mk a h` | `Core.Prelude` |
| `（ a ， b ）` |  |  | `Prod.mk a b`; `（ a ， b ， c ）` is `Prod.mk a (Prod.mk b c)` | `Core.Prelude` |
| `｛ a ｝⟨ β ⟩` |  |  | `Singleton.singleton β a` | `Core.Core` |

## Algebra

| Write | Code | Binds | Lean | Module |
|---|---|---|---|---|
| `# n` |  | 1000 | `Nat.cast n`, for a numeral | `Algebra.Arithmetic.NatCast` |
| `#⟨ R ⟩ n` |  |  | `Nat.cast R n`, for a numeral | `Algebra.Arithmetic.NatCast` |
| `-# n` |  | 80 right | `Neg.neg (Nat.cast n)`, for a numeral | `Algebra.Arithmetic.NatCast` |
| `-⟨ n +1⟩` |  |  | `Int.negSucc n` | `Algebra.Arithmetic.Int` |
| `Additive.of_mul· a` |  |  | `DFunLike.coe Additive.ofMul a` | `Algebra.Group.TypeTags.Basic.Additive` |
| `Additive.to_mul· a` |  |  | `DFunLike.coe Additive.toMul a` | `Algebra.Group.TypeTags.Basic.Additive` |
| `ChainComplexᶜ 𝒱 α` |  |  | the category on `ChainComplex V α` | `Algebra.Homology.HomologicalComplex` |
| `CochainComplex.Plusᶜ 𝒞` |  |  | the category on `CochainComplex.Plus C` | `Algebra.Homology.CochainComplexPlus.CochainComplex` |
| `CochainComplex.shift 𝒞` |  |  | `CochainComplex.instHasShiftInt 𝒞` | `Algebra.Homology.HomotopyCategory.Shift.CochainComplex` |
| `CochainComplexᶜ 𝒱 α` |  |  | the category on `CochainComplex V α` | `Algebra.Homology.HomologicalComplex` |
| `DerivedCategoryᶜ 𝒞` |  |  | `instCategoryDerivedCategory 𝒞` | `Algebra.Homology.DerivedCategory.Basic` |
| `FgModuleCatᶜ R` |  |  | the category on `FGModuleCat R` | `Algebra.Category.FgModuleCat.Basic` |
| `FreeAddMonoid.to_list· a` |  |  | `DFunLike.coe FreeAddMonoid.toList a` | `Algebra.FreeMonoid.Basic.FreeAddMonoid` |
| `FreeMonoid.to_list· a` |  |  | `DFunLike.coe FreeMonoid.toList a` | `Algebra.FreeMonoid.Basic.FreeMonoid` |
| `HomologicalComplexᶜ 𝒱 c` |  |  | `HomologicalComplex.instCategory 𝒱 c` | `Algebra.Homology.HomologicalComplex` |
| `HomotopyCategory.Plusᶜ 𝒞` |  |  | the category on `HomotopyCategory.Plus C` | `Algebra.Homology.HomotopyCategory.Plus.HomotopyCategory` |
| `HomotopyCategoryᶜ 𝒱 c` |  |  | `instCategoryHomotopyCategory 𝒱 c` | `Algebra.Homology.HomotopyCategory` |
| `Multiplicative.of_add· a` |  |  | `DFunLike.coe Multiplicative.ofAdd a` | `Algebra.Group.TypeTags.Basic.Multiplicative` |
| `Multiplicative.to_add· a` |  |  | `DFunLike.coe Multiplicative.toAdd a` | `Algebra.Group.TypeTags.Basic.Multiplicative` |
| `MvPolynomial.C· a` |  |  | `DFunLike.coe MvPolynomial.C a` | `Algebra.MvPolynomial.Basic.MvPolynomial` |
| `MvPolynomial.aeval· f p` |  |  | `DFunLike.coe (MvPolynomial.aeval f) p` | `Algebra.MvPolynomial.Eval.MvPolynomial` |
| `MvPolynomial.map· f p` |  |  | `DFunLike.coe (MvPolynomial.map f) p` | `Algebra.MvPolynomial.Eval.MvPolynomial` |
| `MvPolynomial.monomial· s a` |  |  | `DFunLike.coe (MvPolynomial.monomial s) a` | `Algebra.MvPolynomial.Basic.MvPolynomial` |
| `MvPolynomial.pderiv· i p` |  |  | `DFunLike.coe (MvPolynomial.pderiv i) p` | `Algebra.MvPolynomial.PDeriv.MvPolynomial` |
| `MvPolynomial.rename· f p` |  |  | `DFunLike.coe (MvPolynomial.rename f) p` | `Algebra.MvPolynomial.Rename.MvPolynomial` |
| `Pi.single₁ i x` |  |  | `Pi.single i x` | `Algebra.Notation.Pi.Basic.Pi` |
| `Polynomial.aeval· x p` |  |  | `DFunLike.coe (Polynomial.aeval x) p` | `Algebra.Polynomial.AlgebraMap.Polynomial` |
| `Polynomial.derivative· p` |  |  | `DFunLike.coe Polynomial.derivative p` | `Algebra.Polynomial.Derivative.Polynomial` |
| `Polynomial.monomial· n a` |  |  | `DFunLike.coe (Polynomial.monomial n) a` | `Algebra.Polynomial.Basic.Polynomial` |
| `PresheafOfModulesᶜ R` |  |  | `PresheafOfModules.instCategory R` | `Algebra.Category.ModuleCat.Presheaf` |
| `SheafOfModulesᶜ R` |  |  | `SheafOfModules.instCategory R` | `Algebra.Category.ModuleCat.Sheaf` |
| `ShortComplexᶜ 𝒞` |  |  | `ShortComplex.instCategory 𝒞` | `Algebra.Homology.ShortComplex.Basic` |
| `SnakeInputᶜ 𝒞` |  |  | `CategoryTheory.ShortComplex.SnakeInput.instCategory 𝒞` | `Algebra.Homology.ShortComplex.SnakeLemma` |
| `SpectralSequenceᶜ 𝒞 c r₀` |  |  | `CategoryTheory.SpectralSequence.instCategory 𝒞 c r₀` | `Algebra.Homology.SpectralSequence.Basic` |
| `conj R` |  |  | `starRingEnd R` | `Algebra.Star.Basic` |
| `⁅ a ， b ⁆` |  |  | `Bracket.bracket a b` | `Algebra.Notation.Bracket` |
| `ℍ⟨ R ⟩` |  |  | `Quaternion R` | `Algebra.Quaternion` |
| `ℕ↑ n` |  |  | `Nat.cast n` | `Algebra.Arithmetic.NatCast` |
| `ℚ` |  |  | `Rat` | `Algebra.Arithmetic.Rat` |
| `ℚ# n` |  |  | `Nat.cast n` at `Rat`, for a numeral | `Algebra.Arithmetic.Rat` |
| `ℤ# n` |  |  | `Nat.cast n` at `Int`, for a numeral | `Algebra.Arithmetic.Int` |
| `ℤ↑ a` |  |  | `Int.cast a` | `Algebra.Arithmetic.Int` |
| `⅟ a` |  | 1000 right | `Invertible.invOf a` | `Algebra.Group.Invertible.Defs` |
| `↑ℤ n` |  | 1000 right | `Nat.cast n` at `Int` | `Algebra.Arithmetic.Int` |
| `↟ f` |  | 1000 right | `ModuleCat.ofHom f` | `Algebra.Category.ModuleCat.Basic` |
| `↥ˢᴹ X` |  | 1000 right | `SemimoduleCat.carrier X` | `Algebra.Category.ModuleCat.Semi` |
| `↥ᴬ X` |  | 1000 right | `AlgCat.carrier X` | `Algebra.Category.AlgCat.Basic` |
| `↥ᴮᴬ X` |  | 1000 right | `BialgCat.carrier X` | `Algebra.Category.BialgCat.Basic` |
| `↥ᴴ X` |  | 1000 right | `HopfAlgCat.carrier X` | `Algebra.Category.HopfAlgCat.Basic` |
| `↥ᴹ X` |  | 1000 right | `ModuleCat.carrier X` | `Algebra.Category.ModuleCat.Basic` |
| `↥ᶜᴬ X` |  | 1000 right | `CommAlgCat.carrier X` | `Algebra.Category.CommAlgCat.Basic` |
| `↥ᶜᴮᴬ X` |  | 1000 right | `CommBialgCat.carrier X` | `Algebra.Category.CommBialgCat` |
| `↥ᶜᴴ X` |  | 1000 right | `CommHopfAlgCat.X X` | `Algebra.Category.CommHopfAlgCat` |
| `∏ᶠ∈ s f` |  |  | `finprod (fun x => finprod (Membership.mem s x) (fun _ => f x))` | `Algebra.BigOperators.Finprod` |
| `∏ᶠ f` |  | 1000 right | `finprod f` | `Algebra.BigOperators.Finprod` |
| `∏∈ s f` |  |  | `Finset.prod s f` | `Algebra.BigOperators.Group.Finset.Defs` |
| `∏ f` |  | 1000 right | `Finset.prod Finset.univ f` | `Algebra.BigOperators.Group.Finset.Defs` |
| `∑ᶠ∈ s f` |  |  | `finsum (fun x => finsum (Membership.mem s x) (fun _ => f x))` | `Algebra.BigOperators.Finprod` |
| `∑ᶠ f` |  | 1000 right | `finsum f` | `Algebra.BigOperators.Finprod` |
| `∑∈ s f` |  |  | `Finset.sum s f` | `Algebra.BigOperators.Group.Finset.Defs` |
| `∑ f` |  | 1000 right | `Finset.sum Finset.univ f` | `Algebra.BigOperators.Group.Finset.Defs` |
| `∣ a ∣` |  |  | `abs a` | `Algebra.Order.Group.Unbundled.Abs` |
| `⌈ a ⌉` |  |  | `Int.ceil a` | `Algebra.Order.Floor.Defs` |
| `⌈ a ⌉₊` |  |  | `Nat.ceil a` | `Algebra.Order.Floor.Defs` |
| `⌈ r ⌉ₑ` |  |  | `ENat.ceil r` | `Algebra.Order.Floor.Extended` |
| `⌊ a ⌋` |  |  | `Int.floor a` | `Algebra.Order.Floor.Defs` |
| `⌊ a ⌋₊` |  |  | `Nat.floor a` | `Algebra.Order.Floor.Defs` |
| `⌊ r ⌋ₑ` |  |  | `ENat.floor r` | `Algebra.Order.Floor.Extended` |
| `p %ₘ q` |  | 70 left | `Polynomial.modByMonic p q` | `Algebra.Polynomial.Div` |
| `a -ᵥ b` |  | 65 left | `VSub.vsub a b` | `Algebra.Notation.Defs` |
| `a -ᵥ⟨ G ⟩ b` |  | 65 left | `VSub.vsub G a b` | `Algebra.Notation.Defs` |
| `p /ₘ q` |  | 70 left | `Polynomial.divByMonic p q` | `Algebra.Polynomial.Div` |
| `a /ₚ b` |  | 70 left | `divp a b` | `Algebra.Group.Units.Defs` |
| `a /ₛ b` |  | 65 left | `SDiv.sdiv a b` | `Algebra.Notation.Defs` |
| `a /ₛ⟨ G ⟩ b` |  | 65 left | `SDiv.sdiv G a b` | `Algebra.Notation.Defs` |
| `a /∙ b` |  | 70 left | `Rat.divInt a b` | `Algebra.Arithmetic.Rat` |
| `m <• r` |  | 73 left | `HSMul.hSMul (MulOpposite.op r) m` | `Algebra.Opposites` |
| `R [T⁻¹]` |  | 1024 left | `LaurentPolynomial R` | `Algebra.Polynomial.Laurent` |
| `R [X]` |  | 1024 left | `Polynomial R` | `Algebra.Polynomial.Basic` |
| `R [ε]` |  | 1024 left | `DualNumber R` | `Algebra.DualNumber` |
| `x ^ℤ n` |  | 80 right | `HPow.hPow x n` at `Int` | `Algebra.Arithmetic.Int` |
| `a ~ᵤ b` | `a ~ᵤᵖ b` | 50 | `Associated a b` | `Algebra.GroupWithZero.Associated` |
| `α ˢʸᵐ` |  | 1024 left | `SymAlg α` | `Algebra.Symmetrized` |
| `α ˣ` |  | 1024 left | `Units α` | `Algebra.Group.Units.Defs` |
| `α ᵃᵒᵖ` |  | 1024 left | `AddOpposite α` | `Algebra.Opposites` |
| `α ᵐᵒᵖ` |  | 1024 left | `MulOpposite α` | `Algebra.Opposites` |
| `α ᵐ⁰` |  | 1024 left | `WithZero (Multiplicative α)` | `Algebra.Group.WithOne.Defs` |
| `n •ℤ x` |  | 73 right | `HSMul.hSMul n x` at `Int` | `Algebra.Arithmetic.Int` |
| `M ⁰` |  | 1024 left | `nonZeroDivisors M` | `Algebra.GroupWithZero.NonZeroDivisors` |
| `a ⁺` |  | 1024 left | `PosPart.posPart a` | `Algebra.Notation` |
| `a ⁺ᵐ` |  | 1024 left | `OneLePart.oneLePart a` | `Algebra.Notation` |
| `a ⁻` |  | 1024 left | `NegPart.negPart a` | `Algebra.Notation` |
| `a ⁻ᵐ` |  | 1024 left | `LeOnePart.leOnePart a` | `Algebra.Notation` |
| `α →*o β` |  | 0 right | `OrderMonoidHom α β` | `Algebra.Order.Hom.Monoid` |
| `α →*₀o β` |  | 0 right | `OrderMonoidWithZeroHom α β` | `Algebra.Order.Hom.MonoidWithZero` |
| `α →*₀ β` |  | 0 right | `MonoidWithZeroHom α β` | `Algebra.GroupWithZero.Hom` |
| `M →* N` |  | 0 right | `MonoidHom M N` | `Algebra.Group.Hom.Defs` |
| `α →+*o β` |  | 0 | `OrderRingHom α β` | `Algebra.Order.Hom.Ring` |
| `α →+* β` |  | 0 right | `RingHom α β` | `Algebra.Ring.Hom.Defs` |
| `α →+o β` |  | 0 right | `OrderAddMonoidHom α β` | `Algebra.Order.Hom.Monoid` |
| `M →+ N` |  | 0 right | `AddMonoidHom M N` | `Algebra.Group.Hom.Defs` |
| `A →ₐ⟨ R ⟩ B` |  | 0 right | `AlgHom R A B` | `Algebra.Algebra.Hom` |
| `L →ₗ⁅⁆⟨ R ⟩ L'` |  | 0 right | `LieHom R L L'` | `Algebra.Lie.Basic` |
| `M →ₗ⟨ R ⟩ N` |  | 0 right | `LinearMap (RingHom.id R) M N` | `Algebra.Module.LinearMap.Defs` |
| `M →ₙ* N` |  | 0 right | `MulHom M N` | `Algebra.Group.Hom.Defs` |
| `α →ₙ+* β` |  | 0 right | `NonUnitalRingHom α β` | `Algebra.Ring.Hom.Defs` |
| `M →ₙ+ N` |  | 0 right | `AddHom M N` | `Algebra.Group.Hom.Defs` |
| `A →ₙₐ⟨ R ⟩ B` |  | 0 right | `NonUnitalAlgHom (MonoidHom.id R) A B` | `Algebra.Algebra.NonUnitalHom` |
| `E →ₚ⟨ R ⟩ F` |  | 0 right | `PositiveLinearMap R E F` | `Algebra.Order.Module.PositiveLinearMap` |
| `M →ₛₗ⟨ σ ⟩ N` |  | 0 right | `LinearMap σ M N` | `Algebra.Module.LinearMap.Defs` |
| `A →⋆* B` |  | 0 right | `StarMonoidHom A B` | `Algebra.Star.MonoidHom` |
| `A →⋆ₐ⟨ R ⟩ B` |  | 0 right | `StarAlgHom R A B` | `Algebra.Star.StarAlgHom` |
| `A →⋆ₙ+* B` |  | 0 right | `NonUnitalStarRingHom A B` | `Algebra.Star.StarRingHom` |
| `A →⋆ₙₐ⟨ R ⟩ B` |  | 0 right | `NonUnitalStarAlgHom R A B` | `Algebra.Star.StarAlgHom` |
| `S₁ →◃ S₂` |  | 0 right | `ShelfHom S₁ S₂` | `Algebra.Quandle` |
| `f ∘ₗ g` |  | 80 right | `LinearMap.comp f g` | `Algebra.Module.LinearMap.Defs` |
| `f ∘ₛₗ g` |  | 90 right | `LinearMap.comp f g` | `Algebra.Module.LinearMap.Defs` |
| `f ∘ₛₗ⟨ σ ⟩ g` |  | 90 right | `LinearMap.comp σ f g` | `Algebra.Module.LinearMap.Defs` |
| `a ∣ᵣ b` | `a ∣ᵣᵖ b` | 50 | `RightDvd a b` | `Algebra.Divisibility.Basic` |
| `α ≃*o β` |  | 0 | `OrderMonoidIso α β` | `Algebra.Order.Hom.Monoid` |
| `M ≃* N` |  | 0 | `MulEquiv M N` | `Algebra.Group.Equiv.Defs` |
| `α ≃+*o β` |  | 0 | `OrderRingIso α β` | `Algebra.Order.Hom.Ring` |
| `R ≃+* S` |  | 0 | `RingEquiv R S` | `Algebra.Ring.Equiv` |
| `α ≃+o β` |  | 0 | `OrderAddMonoidIso α β` | `Algebra.Order.Hom.Monoid` |
| `M ≃+ N` |  | 0 | `AddEquiv M N` | `Algebra.Group.Equiv.Defs` |
| `A ≃ₐ⟨ R ⟩ B` |  | 0 | `AlgEquiv R A B` | `Algebra.Algebra.Equiv` |
| `L ≃ₗ⁅⁆⟨ R ⟩ L'` |  | 0 | `LieEquiv R L L'` | `Algebra.Lie.Basic` |
| `M ≃ₗ⟨ R ⟩ N` |  | 0 | `LinearEquiv (RingHom.id R) M N` | `Algebra.Module.Equiv.Defs` |
| `M ≃ₛₗ⟨ σ ， τ ⟩ N` |  | 0 | `LinearEquiv σ τ M N` | `Algebra.Module.Equiv.Defs` |
| `A ≃⋆* B` |  | 0 | `StarMulEquiv A B` | `Algebra.Star.MonoidHom` |
| `A ≃⋆+* B` |  | 0 | `StarRingEquiv A B` | `Algebra.Star.StarRingHom` |
| `A ≃⋆ₐ⟨ R ⟩ B` |  | 0 | `StarAlgEquiv R A B` | `Algebra.Star.StarAlgHom` |
| `e₁ ≪≫ₗ e₂` |  | 80 left | `LinearEquiv.trans e₁ e₂` | `Algebra.Module.Equiv.Defs` |
| `a ⋆` |  | 1024 left | `KStar.kstar a` | `Algebra.Order.Kleene` |
| `b ⌈/⌉ a` |  | 70 left | `CeilDiv.ceilDiv b a` | `Algebra.Order.Floor.Div` |
| `b ⌊/⌋ a` |  | 70 left | `FloorDiv.floorDiv b a` | `Algebra.Order.Floor.Div` |
| `x ◃ y` |  | 65 right | `Shelf.act x y` | `Algebra.Quandle` |
| `A ⧸ s` |  | 35 | `HasQuotient.Quotient A s` | `Algebra.Quotient` |
| `⟦ ρ ⟧ʳ g v` |  |  | `DFunLike.coe (DFunLike.coe ρ g) v` at `LinearMap` | `Algebra.Module.LinearMap.Defs` |
| `⟦ B ⟧₂ x y` |  |  | `DFunLike.coe (DFunLike.coe B x) y` at `LinearMap` | `Algebra.Module.LinearMap.Defs` |
| `⨁ β` |  | 1000 right | `DirectSum β` | `Algebra.DirectSum.Basic` |
| `𝐂 a` |  | 1000 right | `Polynomial.C a` | `Algebra.Polynomial.Basic` |
| `𝐗` |  |  | `Polynomial.X` | `Algebra.Polynomial.Basic` |

## AlgebraicGeometry

| Write | Code | Binds | Lean | Module |
|---|---|---|---|---|
| `Scheme.base f` |  |  | `(Scheme.Hom.toLRSHom' f) .toHom.base` | `AlgebraicGeometry.Scheme.Scheme` |
| `Scheme.presheaf X` |  |  | `X .toLocallyRingedSpace.toSheafedSpace.toPresheafedSpace.presheaf` | `AlgebraicGeometry.Scheme.Scheme` |
| `Scheme.presheafed X` |  |  | `X .toLocallyRingedSpace.toSheafedSpace.toPresheafedSpace` | `AlgebraicGeometry.Scheme.Scheme` |
| `Scheme.sheafed X` |  |  | `X .toLocallyRingedSpace.toSheafedSpace` | `AlgebraicGeometry.Scheme.Scheme` |
| `Scheme.top X` |  |  | `X .toLocallyRingedSpace.toSheafedSpace.toPresheafedSpace.carrier` | `AlgebraicGeometry.Scheme.Scheme` |
| `Γˢ X U` |  |  | `X .presheaf.obj (Opposite.op U)` | `AlgebraicGeometry.Scheme` |
| `↥ˢ X` |  | 1000 right | `X .toLocallyRingedSpace.toSheafedSpace.toPresheafedSpace.carrier.carrier` | `AlgebraicGeometry.Scheme` |
| `f ''ᵁ U` |  | 90 right | `(AlgebraicGeometry.Scheme.Hom.opensFunctor f) .obj U` | `AlgebraicGeometry.OpenImmersion` |
| `f ⁻¹ᵁ U` |  | 90 right | `(TopologicalSpace.Opens.map (Scheme.Hom.toLRSHom' f) .toHom.base) .obj U` | `AlgebraicGeometry.Scheme` |
| `f ∣_ U` |  | 85 left | `AlgebraicGeometry.morphismRestrict f U` | `AlgebraicGeometry.Restrict` |
| `X ⤏ Y` |  | 10 | `AlgebraicGeometry.Scheme.RationalMap X Y` | `AlgebraicGeometry.Birational.RationalMap` |

## AlgebraicTopology

| Write | Code | Binds | Lean | Module |
|---|---|---|---|---|
| `BifibrantObjectᶜ 𝒞` |  |  | the category on `BifibrantObject C` | `AlgebraicTopology.ModelCategory.Bifibrant` |
| `CofibrantObjectᶜ 𝒞` |  |  | the category on `CofibrantObject C` | `AlgebraicTopology.ModelCategory.Bifibrant` |
| `CosimplicialObject.Augmentedᶜ 𝒞` |  |  | `CategoryTheory.CosimplicialObject.instCategoryAugmented 𝒞` | `AlgebraicTopology.SimplicialObject.Basic.CosimplicialObject` |
| `CosimplicialObject.Truncatedᶜ 𝒞 n` |  |  | `CategoryTheory.CosimplicialObject.instCategoryTruncated 𝒞 n` | `AlgebraicTopology.SimplicialObject.Basic.CosimplicialObject` |
| `CosimplicialObjectᶜ 𝒞` |  |  | the category on `CosimplicialObject C` | `AlgebraicTopology.SimplicialObject.Basic` |
| `FibrantObjectᶜ 𝒞` |  |  | the category on `FibrantObject C` | `AlgebraicTopology.ModelCategory.Bifibrant` |
| `HomologyPretheoryᶜ 𝒞 c` |  |  | `TopPair.HomologyPretheory.instCategory 𝒞 c` | `AlgebraicTopology.EilenbergSteenrod` |
| `SSet.Truncatedᶜ n` |  |  | the category on `SSet.Truncated n` | `AlgebraicTopology.SimplicialSet.Basic.SSet` |
| `SSetᶜ` |  |  | the category on `SSet` | `AlgebraicTopology.SimplicialSet.Basic` |
| `SimplexCategory.Truncatedᶜ n` |  |  | the category on `SimplexCategory.Truncated n` | `AlgebraicTopology.SimplexCategory.Defs.SimplexCategory` |
| `SimplicialObject.Augmentedᶜ 𝒞` |  |  | `CategoryTheory.SimplicialObject.instCategoryAugmented 𝒞` | `AlgebraicTopology.SimplicialObject.Basic.SimplicialObject` |
| `SimplicialObject.Splitᶜ 𝒞` |  |  | `CategoryTheory.SimplicialObject.instCategorySplit 𝒞` | `AlgebraicTopology.SimplicialObject.Split.SimplicialObject` |
| `SimplicialObjectᶜ 𝒞` |  |  | the category on `SimplicialObject C` | `AlgebraicTopology.SimplicialObject.Basic` |
| `Δ⟨ n ⟩` |  |  | `SSet.stdSimplex.obj (SimplexCategory.mk n)` | `AlgebraicTopology.SimplicialSet.StdSimplex` |
| `⟦ x ⟧ᐞ` |  |  | `DFunLike.coe x` | `AlgebraicTopology.SimplicialSet.StdSimplex` |
| `⦋ n ⦌` |  |  | `SimplexCategory.mk n` | `AlgebraicTopology.SimplexCategory.Defs` |
| `⦋ m ， p ⦌ₙ` |  |  | `(⟨SimplexCategory.mk m, p⟩ : SimplexCategory.Truncated n)` | `AlgebraicTopology.SimplexCategory.Defs` |

## Analysis

| Write | Code | Binds | Lean | Module |
|---|---|---|---|---|
| `Box.Icc· I` |  |  | `DFunLike.coe BoxIntegral.Box.Icc I` | `Analysis.BoxIntegral.Box.Basic.Box` |
| `ContinuousLinearMap.adjoint· A` |  |  | `DFunLike.coe ContinuousLinearMap.adjoint A` | `Analysis.InnerProductSpace.Adjoint.ContinuousLinearMap` |
| `LinearMap.adjoint· A` |  |  | `DFunLike.coe LinearMap.adjoint A` | `Analysis.InnerProductSpace.Adjoint.LinearMap` |
| `Matrix.to_euclidean_lin· A` |  |  | `DFunLike.coe Matrix.toEuclideanLin A` | `Analysis.InnerProductSpace.PiL2.Matrix` |
| `RcLike.im· z` |  |  | `DFunLike.coe RCLike.im z` | `Analysis.RcLike.Basic.RcLike` |
| `RcLike.re· z` |  |  | `DFunLike.coe RCLike.re z` | `Analysis.RcLike.Basic.RcLike` |
| `log⁺ x` |  |  | `Real.posLog x` | `Analysis.SpecialFunctions.Log.PosLog` |
| `π` |  |  | `Real.pi` | `Analysis.SpecialFunctions.Trigonometric.Basic` |
| `‖ x ‖` |  |  | `Norm.norm x` | `Analysis.Normed.Group.Defs` |
| `‖ x ‖₊` |  |  | `NNNorm.nnnorm x` | `Analysis.Normed.Group.Defs` |
| `‖ x ‖₊⟬ i ⟭` |  |  | `NNNorm.nnnorm i x` | `Analysis.Normed.Group.Defs` |
| `‖ x ‖ₑ` |  |  | `ENorm.enorm x` | `Analysis.Normed.Group.Defs` |
| `‖ x ‖⟬ i ⟭` |  |  | `Norm.norm i x` | `Analysis.Normed.Group.Defs` |
| `ℍ` |  |  | `UpperHalfPlane` | `Analysis.Complex.UpperHalfPlane.Basic` |
| `℘ L` |  |  | `PeriodPair.weierstrassP L` | `Analysis.SpecialFunctions.Elliptic.Weierstrass` |
| `℘' L` |  |  | `PeriodPair.derivWeierstrassP L` | `Analysis.SpecialFunctions.Elliptic.Weierstrass` |
| `ℝ*` |  |  | `Hyperreal` | `Analysis.Real.Hyperreal` |
| `ℝ↑ x` |  |  | `RCLike.ofReal x` | `Analysis.RcLike.Basic` |
| `√ x` |  | 1000 right | `Real.sqrt x` | `Analysis.Real.Sqrt` |
| `f =O⟨ l ⟩ g` | `f =Oᵖ⟨ l ⟩ g` | 100 | `Asymptotics.IsBigO l f g` | `Analysis.Asymptotics.Defs` |
| `f =o⟨ l ⟩ g` | `f =oᵖ⟨ l ⟩ g` | 100 | `Asymptotics.IsLittleO l f g` | `Analysis.Asymptotics.Defs` |
| `f =Θ⟨ l ⟩ g` | `f =Θᵖ⟨ l ⟩ g` | 100 | `Asymptotics.IsTheta l f g` | `Analysis.Asymptotics.Defs` |
| `f ~⟨ l ⟩ g` | `f ~ᵖ⟨ l ⟩ g` | 50 | `Asymptotics.IsEquivalent l f g` | `Analysis.Asymptotics.AsymptoticEquivalent` |
| `K ᗮ` |  | 1024 left | `Submodule.orthogonal K` | `Analysis.InnerProductSpace.Orthogonal` |
| `P →ᵃⁱ⟨ k ， V ， W ⟩ Q` |  | 0 right | `AffineIsometry k P Q V W` | `Analysis.Normed.Affine.Isometry` |
| `E →ₗᵢ⟨ R ⟩ F` |  | 0 right | `LinearIsometry (RingHom.id R) E F` | `Analysis.Normed.Operator.LinearIsometry` |
| `E →ₛₗᵢ⟨ σ ⟩ F` |  | 0 right | `LinearIsometry σ E F` | `Analysis.Normed.Operator.LinearIsometry` |
| `P ≃ᵃⁱ⟨ k ， V ， W ⟩ Q` |  | 0 | `AffineIsometryEquiv k P Q V W` | `Analysis.Normed.Affine.Isometry` |
| `E ≃ₗᵢ⟨ R ⟩ F` |  | 0 | `LinearIsometryEquiv (RingHom.id R) E F` | `Analysis.Normed.Operator.LinearIsometry` |
| `E ≃ₛₗᵢ⟨ σ ， τ ⟩ F` |  | 0 | `LinearIsometryEquiv σ τ E F` | `Analysis.Normed.Operator.LinearIsometry` |
| `x ─⟨ 𝕜 ⟩ y` |  | 64 | `segment 𝕜 x y` | `Analysis.Convex.Segment` |
| `U ⟂ V` | `U ⟂ᵖ V` | 50 | `Submodule.IsOrtho U V` | `Analysis.InnerProductSpace.Orthogonal` |
| `⟦ b ⟧ʰᵇ` |  |  | `DFunLike.coe b` at `HilbertBasis` | `Analysis.InnerProductSpace.L2Space` |
| `⟦ f ⟧ᵃⁱ` |  |  | `DFunLike.coe f` | `Analysis.Normed.Affine.Isometry` |
| `⟦ e ⟧ᵃⁱᵉ` |  |  | `DFunLike.coe e` | `Analysis.Normed.Affine.Isometry` |
| `⟦ b ⟧ᵒ` |  |  | `DFunLike.coe b` at `OrthonormalBasis` | `Analysis.InnerProductSpace.PiL2` |
| `⟪ x ， y ⟫_⟨ 𝕜 ⟩` |  |  | `Inner.inner 𝕜 x y` | `Analysis.InnerProductSpace.Defs` |
| `𝐞` |  |  | `Real.fourierChar` | `Analysis.Complex.Circle` |
| `𝓕 f` |  |  | `FourierTransform.fourier f`, from a type to itself | `Analysis.Fourier.Notation` |
| `𝓕⁻ f` |  |  | `FourierTransformInv.fourierInv f`, from a type to itself | `Analysis.Fourier.Notation` |
| `𝓢 E F` |  |  | `SchwartzMap E F` | `Analysis.Distribution.SchwartzSpace.Basic` |
| `𝓢ℂ E F` |  |  | `SchwartzMap E F`, for a complex space `F` | `Analysis.Distribution.SchwartzSpace.Basic` |
| `𝔻` |  |  | `Complex.UnitDisc` | `Analysis.Complex.UnitDisc.Basic` |
| `𝕔𝔻` |  |  | `Complex.UnitClosedDisc` | `Analysis.Complex.UnitDisc.Basic` |

## Basic

| Write | Code | Binds | Lean | Module |
|---|---|---|---|---|
| `SignType.sign· a` |  |  | `DFunLike.coe SignType.sign a` | `Basic.Sign.Defs.SignType` |
| `ℂ` |  |  | `Complex` | `Basic.Complex.Basic` |
| `ℂ# n` |  |  | `Nat.cast n` at `Complex`, for a numeral | `Basic.Complex.Basic` |
| `ℝ` |  |  | `Real` | `Basic.Real.Basic` |
| `ℝ# n` |  |  | `Nat.cast n` at `Real`, for a numeral | `Basic.Real.Basic` |
| `ℝ≥0` |  |  | `NNReal` | `Basic.NnReal.Defs` |
| `ℝ≥0# n` |  |  | `Nat.cast n` at `NNReal`, for a numeral | `Basic.NnReal.Defs` |
| `ℝ≥0∞` |  |  | `ENNReal` | `Basic.EnnReal.Basic` |
| `ℝ≥0∞# n` |  |  | `Nat.cast n` at `ENNReal`, for a numeral | `Basic.EnnReal.Basic` |
| `↑ℂ x` |  | 1000 right | `Complex.ofReal x` | `Basic.Complex.Basic` |
| `↑ℝ≥0∞ x` |  | 1000 right | `ENNReal.ofNNReal x` | `Basic.EnnReal.Basic` |
| `↑ℝ x` |  | 1000 right | `NNReal.toReal x` | `Basic.NnReal.Defs` |
| `∃! p` | `∃!ᵖ p` |  | `ExistsUnique p` | `Basic.ExistsUnique` |
| `∞` |  |  | `⊤` | `Basic.EnnReal.Basic` |
| `x ^ℂ n` |  | 80 right | `HPow.hPow x n` at `Complex` | `Basic.Complex.Basic` |
| `x ^ℝ n` |  | 80 right | `HPow.hPow x n` at `Real` | `Basic.Real.Basic` |
| `s ×ℂ t` |  | 72 left | `Complex.reProdIm s t` | `Basic.Complex.Basic` |
| `α ᵒᵖ` |  | 1024 left | `Opposite α` | `Basic.Opposite` |
| `X ᵒᵖ₀` |  | 1024 left | `Opposite.op X` | `Basic.Opposite` |
| `n •ℂ x` |  | 73 right | `HSMul.hSMul n x` at `Complex` | `Basic.Complex.Basic` |
| `n •ℝ x` |  | 73 right | `HSMul.hSMul n x` at `Real` | `Basic.Real.Basic` |
| `α ≃∙ β` |  | 0 | `PEquiv α β` | `Basic.PEquiv` |
| `⟦ s ⟧ˢ⟨ i ⟩` |  |  | `SetLike.coe i s` | `Basic.SetLike.Basic` |
| `⟦ f ⟧ᵉ⟨ i ⟩` |  |  | `DFunLike.coe f` | `Basic.FunLike.Equiv` |
| `⟦ f ⟧⟨ i ⟩` |  |  | `DFunLike.coe i f` | `Basic.FunLike.Basic` |
| `𝟘ℂ` |  |  | `OfNat.ofNat 0` at `Complex` | `Basic.Complex.Basic` |
| `𝟘ℝ` |  |  | `OfNat.ofNat 0` at `Real` | `Basic.Real.Basic` |
| `𝟙ℂ` |  |  | `OfNat.ofNat 1` at `Complex` | `Basic.Complex.Basic` |
| `𝟙ℝ` |  |  | `OfNat.ofNat 1` at `Real` | `Basic.Real.Basic` |

## Batteries

| Write | Code | Binds | Lean | Module |
|---|---|---|---|---|
| `ℚ↑ a` |  |  | `Rat.cast a` | `Batteries.Classes.RatCast` |
| `l₁ <+~ l₂` | `l₁ <+~ᵖ l₂` | 50 | `List.Subperm l₁ l₂` | `Batteries.Data.List.Basic` |

## CategoryTheory

| Write | Code | Binds | Lean | Module |
|---|---|---|---|---|
| `Actionᶜ 𝒱 G` |  |  | `Action.instCategory 𝒱 G` | `CategoryTheory.Action.Basic` |
| `AddGrpᶜ 𝒞` |  |  | `CategoryTheory.AddGrp.instCategory 𝒞` | `CategoryTheory.Monoidal.Grp` |
| `AddModᶜ 𝒞 𝒟 A` |  |  | `CategoryTheory.AddMod.instCategory 𝒞 𝒟 A` | `CategoryTheory.Monoidal.Mod` |
| `AddMonᶜ 𝒞` |  |  | `CategoryTheory.AddMon.instCategory 𝒞` | `CategoryTheory.Monoidal.Mon` |
| `Adj-Homˢ a b` |  |  | `CategoryTheory.Bicategory.Adj.instCategoryStructHom a b` | `CategoryTheory.Bicategory.Adjunction.Adj` |
| `Adj-Homᶜ a b` |  |  | `CategoryTheory.Bicategory.Adj.instCategoryHom a b` | `CategoryTheory.Bicategory.Adjunction.Adj` |
| `Adjˢ 𝔅` |  |  | `CategoryTheory.Bicategory.Adj.instCategoryStruct 𝔅` | `CategoryTheory.Bicategory.Adjunction.Adj` |
| `Adjᵇ 𝔅` |  |  | `CategoryTheory.Bicategory.Adj.inst 𝔅` | `CategoryTheory.Bicategory.Adjunction.Adj` |
| `Arrowᶜ 𝒯` |  |  | `instCategoryArrow 𝒯` | `CategoryTheory.Comma.Arrow` |
| `Bimodᶜ A B` |  |  | `Bimod.instCategory A B` | `CategoryTheory.Monoidal.Bimod` |
| `Bimonᶜ 𝒞` |  |  | `CategoryTheory.Bimon.instCategory 𝒞` | `CategoryTheory.Monoidal.Bimon` |
| `BinaryBiconeᶜ 𝒞 P Q` |  |  | `CategoryTheory.Limits.BinaryBicone.category 𝒞 P Q` | `CategoryTheory.Limits.Shapes.BinaryBiproducts` |
| `CatCommSqOverᶜ F G 𝒳` |  |  | `CategoryTheory.Limits.CategoricalPullback.CatCommSqOver.instCategory F G 𝒳` | `CategoryTheory.Limits.Shapes.Pullback.Categorical.Basic` |
| `CatCospanTransformᶜ F G F' G'` |  |  | `CategoryTheory.Limits.CatCospanTransform.category F G F' G'` | `CategoryTheory.Limits.Shapes.Pullback.Categorical.CatCospanTransform` |
| `CategoricalPullbackᶜ F G` |  |  | `CategoryTheory.Limits.CategoricalPullback.instCategory F G` | `CategoryTheory.Limits.Shapes.Pullback.Categorical.Basic` |
| `Centerᵠ 𝒞` |  |  | `CategoryTheory.Center.instQuiver 𝒞` | `CategoryTheory.Monoidal.Center` |
| `Centerᶜ 𝒞` |  |  | `CategoryTheory.Center.instCategory 𝒞` | `CategoryTheory.Monoidal.Center` |
| `CoEilenbergMooreˢ G` |  |  | `CategoryTheory.Comonad.Coalgebra.instCategoryStruct G` | `CategoryTheory.Monad.Algebra` |
| `CoEilenbergMooreᶜ G` |  |  | `CategoryTheory.Comonad.Coalgebra.eilenbergMoore G` | `CategoryTheory.Monad.Algebra` |
| `Coconeᶜ F` |  |  | `Limits.Cocone.category F` | `CategoryTheory.Limits.Cones` |
| `CommComonᶜ 𝒞` |  |  | `CategoryTheory.CommComon.instCategory 𝒞` | `CategoryTheory.Monoidal.CommComon` |
| `CommGrpᶜ 𝒞` |  |  | `CategoryTheory.CommGrp.instCategory 𝒞` | `CategoryTheory.Monoidal.CommGrp` |
| `CommMonᶜ 𝒞` |  |  | `CategoryTheory.CommMon.instCategory 𝒞` | `CategoryTheory.Monoidal.CommMon` |
| `CommRingObjCatᶜ 𝒞` |  |  | `CategoryTheory.CommRingObjCat.instCategory 𝒞` | `CategoryTheory.Monoidal.Ring` |
| `Commaᶜ L R` |  |  | `commaCategory L R` | `CategoryTheory.Comma.Basic` |
| `Comonᶜ 𝒞` |  |  | `CategoryTheory.Comon.instCategory 𝒞` | `CategoryTheory.Monoidal.Comon` |
| `CondensedModᶜ R` |  |  | the category on `CondensedMod R` | `Condensed.Module` |
| `CondensedSetᶜ` |  |  | the category on `CondensedSet` | `Condensed.Basic` |
| `Coneᶜ F` |  |  | `Limits.Cone.category F` | `CategoryTheory.Limits.Cones` |
| `Coreᵍ 𝒞` |  |  | `CategoryTheory.coreCategory 𝒞` | `CategoryTheory.Core` |
| `CostructuredArrowᶜ S T` |  |  | `instCategoryCostructuredArrow S T` | `CategoryTheory.Comma.StructuredArrow.Basic` |
| `DayFunctorᶜ 𝒞 𝒱` |  |  | `CategoryTheory.MonoidalCategory.DayFunctor.instCategory 𝒞 𝒱` | `CategoryTheory.Monoidal.DayConvolution.DayFunctor` |
| `DescentDataAsCoalgebraᶜ F f` |  |  | `CategoryTheory.Pseudofunctor.DescentDataAsCoalgebra.instCategory F f` | `CategoryTheory.Sites.Descent.DescentDataAsCoalgebra` |
| `DescentDataᶜ F f` |  |  | `CategoryTheory.Pseudofunctor.DescentData.instCategory F f` | `CategoryTheory.Sites.Descent.DescentData` |
| `Dialᶜ 𝒞` |  |  | `CategoryTheory.Dial.instCategory 𝒞` | `CategoryTheory.Dialectica.Basic` |
| `DifferentialObjectᶜ S 𝒞` |  |  | `CategoryTheory.DifferentialObject.categoryOfDifferentialObjects S 𝒞` | `CategoryTheory.DifferentialObject` |
| `EilenbergMooreˢ T` |  |  | `CategoryTheory.Monad.Algebra.instCategoryStruct T` | `CategoryTheory.Monad.Algebra` |
| `EilenbergMooreᶜ T` |  |  | `CategoryTheory.Monad.Algebra.eilenbergMoore T` | `CategoryTheory.Monad.Algebra` |
| `Elementsᶜ F` |  |  | `CategoryTheory.Functor.Elements.instCategory F` | `CategoryTheory.Elements` |
| `EndMonoidalᶜ ℭ X` |  |  | `CategoryTheory.instCategoryEndMonoidal ℭ X` | `CategoryTheory.Bicategory.End` |
| `EnrichedFunctorᶜ 𝒱 C D` |  |  | `CategoryTheory.EnrichedFunctor.category 𝒱 C D` | `CategoryTheory.Enriched.Basic` |
| `ExactFunctorᶜ 𝒞 𝒟` |  |  | the category on `ExactFunctor C D` | `CategoryTheory.Limits.ExactFunctor` |
| `FilteredObjectᶜ 𝒞 ℐ` |  |  | `CategoryTheory.FilteredObject.instCategory 𝒞 ℐ` | `CategoryTheory.Filtration.Basic` |
| `FintypeCatᶜ` |  |  | the category on `FintypeCat` | `CategoryTheory.FintypeCat` |
| `ForgetEnrichmentᶜ C 𝒲` |  |  | `CategoryTheory.categoryForgetEnrichment C 𝒲` | `CategoryTheory.Enriched.Basic` |
| `FormalCoproductᶜ 𝒞` |  |  | `CategoryTheory.Limits.FormalCoproduct.category 𝒞` | `CategoryTheory.Limits.FormalCoproducts.Basic` |
| `FreeGroupoidᵍ 𝒞` |  |  | `CategoryTheory.instGroupoidFreeGroupoid 𝒞` | `CategoryTheory.Groupoid.FreeGroupoidOfCategory` |
| `FreeReflᶜ q` |  |  | `CategoryTheory.Cat.FreeRefl.instCategory q` | `CategoryTheory.Category.ReflQuiv` |
| `FullSubcategoryᶜ 𝒞 P` |  |  | `ObjectProperty.FullSubcategory.category 𝒞 P` | `CategoryTheory.ObjectProperty.FullSubcategory` |
| `FunctorsInvertingᶜ W 𝒟` |  |  | `CategoryTheory.MorphismProperty.instCategoryFunctorsInverting W 𝒟` | `CategoryTheory.MorphismProperty.IsInvertedBy` |
| `GradedObjectᶜ 𝒞 β` |  |  | `CategoryTheory.GradedObject.categoryOfGradedObjects 𝒞 β` | `CategoryTheory.GradedObject` |
| `GrothendieckTopology.Pointᶜ J` |  |  | `CategoryTheory.GrothendieckTopology.Point.instCategory J` | `CategoryTheory.Sites.Point.Category.GrothendieckTopology` |
| `Grothendieckᶜ F` |  |  | `CategoryTheory.Grothendieck.instCategory F` | `CategoryTheory.Grothendieck` |
| `Grpᶜ 𝒞` |  |  | `CategoryTheory.Grp.instCategory 𝒞` | `CategoryTheory.Monoidal.Grp` |
| `Homᶜ 𝔅 a b` |  |  | `Bicategory.homCategory 𝔅 a b` | `CategoryTheory.Bicategory.Basic` |
| `Indᶜ 𝒞` |  |  | `CategoryTheory.instCategoryInd 𝒞` | `CategoryTheory.Limits.Indization.Category` |
| `InjectiveObjectᶜ 𝒞` |  |  | the category on `InjectiveObject C` | `CategoryTheory.Preadditive.Injective.InjectiveObject` |
| `Joinᶜ 𝒞 𝒟` |  |  | `CategoryTheory.Join.instCategory 𝒞 𝒟` | `CategoryTheory.Join.Basic` |
| `Karoubiᶜ 𝒞` |  |  | `CategoryTheory.Idempotents.Karoubi.instCategory 𝒞` | `CategoryTheory.Idempotents.Karoubi` |
| `Lax.LaxTransˢ 𝔅 ℭ` |  |  | `CategoryTheory.Lax.LaxTrans.instCategoryStructLaxFunctor 𝔅 ℭ` | `CategoryTheory.Bicategory.NaturalTransformation.Lax.Lax` |
| `Lax.LaxTransᵇ 𝔅 ℭ` |  |  | `CategoryTheory.Lax.LaxTrans.LaxFunctor.bicategory 𝔅 ℭ` | `CategoryTheory.Bicategory.FunctorBicategory.Lax.Lax` |
| `Lax.LaxTransᶜ F G` |  |  | `CategoryTheory.Lax.LaxTrans.homCategory F G` | `CategoryTheory.Bicategory.Modification.Lax.Lax` |
| `Lax.OplaxTransˢ 𝔅 ℭ` |  |  | `CategoryTheory.Lax.OplaxTrans.instCategoryStructLaxFunctor 𝔅 ℭ` | `CategoryTheory.Bicategory.NaturalTransformation.Lax.Lax` |
| `Lax.OplaxTransᵇ 𝔅 ℭ` |  |  | `CategoryTheory.Lax.OplaxTrans.LaxFunctor.bicategory 𝔅 ℭ` | `CategoryTheory.Bicategory.FunctorBicategory.Lax.Lax` |
| `Lax.OplaxTransᶜ F G` |  |  | `CategoryTheory.Lax.OplaxTrans.homCategory F G` | `CategoryTheory.Bicategory.Modification.Lax.Lax` |
| `LaxBraidedFunctorᶜ 𝒞 𝒟` |  |  | `CategoryTheory.LaxBraidedFunctor.instCategory 𝒞 𝒟` | `CategoryTheory.Monoidal.Braided.Basic` |
| `LaxMonoidalFunctorᶜ 𝒞 𝒟` |  |  | `CategoryTheory.LaxMonoidalFunctor.instCategory 𝒞 𝒟` | `CategoryTheory.Monoidal.NaturalTransformation` |
| `LeftExactFunctorᶜ 𝒞 𝒟` |  |  | the category on `LeftExactFunctor C D` | `CategoryTheory.Limits.ExactFunctor` |
| `LeftFraction-Localizationᶜ W` |  |  | `CategoryTheory.MorphismProperty.LeftFraction.Localization.instCategory W` | `CategoryTheory.Localization.CalculusOfFractions` |
| `LeftResolutionᶜ Φ X₂` |  |  | `CategoryTheory.LocalizerMorphism.LeftResolution.instCategory Φ X₂` | `CategoryTheory.Localization.Resolution` |
| `LightCondModᶜ R` |  |  | the category on `LightCondMod R` | `Condensed.Light.Module` |
| `LightCondSetᶜ` |  |  | the category on `LightCondSet` | `Condensed.Light.Basic` |
| `Localization'ᶜ W` |  |  | `CategoryTheory.MorphismProperty.instCategoryLocalization' W` | `CategoryTheory.Localization.HasLocalization` |
| `LocallyDiscreteˢ 𝒞` |  |  | `CategoryTheory.LocallyDiscrete.categoryStruct 𝒞` | `CategoryTheory.Bicategory.LocallyDiscrete` |
| `LocallyDiscreteᵇ 𝒞` |  |  | `CategoryTheory.locallyDiscreteBicategory 𝒞` | `CategoryTheory.Bicategory.LocallyDiscrete` |
| `Mat'ᶜ 𝒞` |  |  | `CategoryTheory.Mat_.instCategory 𝒞` | `CategoryTheory.Preadditive.Mat` |
| `Modᶜ 𝒞 𝒟 A` |  |  | `CategoryTheory.Mod.instCategory 𝒞 𝒟 A` | `CategoryTheory.Monoidal.Mod` |
| `Monadᵠ 𝒞` |  |  | `CategoryTheory.instQuiverMonad 𝒞` | `CategoryTheory.Monad.Basic` |
| `MonoOverᶜ 𝒞 X` |  |  | the category on `MonoOver X` | `CategoryTheory.Subobject.MonoOver` |
| `Monᶜ 𝒞` |  |  | `CategoryTheory.Mon.instCategory 𝒞` | `CategoryTheory.Monoidal.Mon` |
| `OneHypercoverᶜ J S` |  |  | `CategoryTheory.GrothendieckTopology.OneHypercover.instCategory J S` | `CategoryTheory.Sites.Hypercover.One` |
