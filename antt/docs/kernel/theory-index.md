# The theory of AnTT: names for the rules that stand inside a row

*An appendix to `theory.md`: names for the rules inside a row, and, at the end, the fixtures that hold each row.*

*This file renames nothing. Every id below is a row id of `theory.md` followed by a dot and a suffix, and names one rule or one equation that the row states without a name of its own. (One exception: the block "The Kan equations" in section 8 has no row id. Its lines get the ids HΠ, HR, HE, HT, beside HV and HU of `theory-universe.md`.) The rule is as `theory.md` has it. The one-line gloss is only there to find it. The ids hold of the frozen version 3.4 too, but for T1.f and J9.w2, which name rules that are stated since 4.0, J9.q at `i : 𝕀` and `α : 𝔽`, which J9 now prints, P4.q, which names a rule that the text of 3.4 lacks, and Δ6.1 and Δ6.2, whose row is newer.*

*Suffixes: `.f` formation, `.i` introduction, `.e` elimination, `.β`, `.η`; otherwise numbers, in the order of the text.*

## Sections 3 and 4

| id | the rule |
|---|---|
| C2.1 | any two proofs of one cofibration are equal |
| C3.1 | `[φ] ≅ [ψ]` gives `φ = ψ : 𝔽` |
| C4.1, C4.2 | from `r = s : 𝕀`, `[r = s]`; and back (reflection) |
| C6.1, C6.2 | from `[φ]` and `[ψ]`, `[φ ∧ ψ]`; and back |
| C7.1, C7.2 | the two injections into `[φ ∨ ψ]` |
| C8.1, C8.2 | `⊥ = (0 = 1)`, `⊤ = (0 = 0)` |
| L2.f | a split of elements is formed where `φ₁ ∨ … ∨ φₙ` holds and `tₖ = tₗ` under `φₖ ∧ φₗ` |
| L2.1 | the split equals `tₖ` where `φₖ` holds |
| L2.2 | `t = [φ₁ ↦ t ∣ … ∣ φₙ ↦ t]` (η) |
| L2.3 | two splits are equal when they are equal under each `φₖ` |

X1's five rules have names of their own: X1-form, X1-face, X1-η, X1-ext, X1-elem.

## Section 5

| id | the rule |
|---|---|
| T1.f | `tp_ℓ form`, with no premise (stated in section 6, after the table of forms) |
| T4.1 | `Type ℓ : tp_{ℓ+1}` |
| T4.2 | `tm(Type ℓ) = tp_ℓ form` |
| T5.1 | the grammar of level expressions |
| T5.2 | two level expressions are equal when they agree under every assignment |
| T5.3 | `ℓ + 1` adds one to every summand |
| T5.4 | `ℓ ≤ ℓ′` means `ℓ ⊔ ℓ′ = ℓ′` |
| T5.5 | substitution of a level for a parameter |
| T5.6 | a declaration with parameters, pairwise distinct, is admitted symbolically |

## Section 6

| id | the rule |
|---|---|
| J0.c1 to J0.c5 | the five ways to form a context: `·`; `Γ, x : J`; `Γ, i : 𝕀`; `Γ, α : 𝔽`; `Γ, [φ]` |
| J0.p | `Γ ⊢ * : [φ]` exactly when `Γ ⊢ φ true` |
| J0.1 | a hypothesis `[φ]` in Γ is true |
| J0.2a, J0.2b | `r = r` is true; `⊤` is true |
| J0.3 | if φ is true and `φ = ψ : 𝔽`, then ψ is true |
| J0.4a, J0.4b | from `r = s` true, `r = s : 𝕀`; and conversely |
| J0.5a, J0.5b, J0.5c | `φ ∧ ψ` from both; φ from it; ψ from it |
| J0.6a, J0.6b | `φ ∨ ψ` from φ; from ψ |
| J0.7a | from `φ ∨ ψ` true, χ true under `[φ]` and under `[ψ]`: χ is true |
| J0.7b | from ⊥, anything is true |
| J1.f to J7.f | the formation rule of each form (the column "formed when") |
| J2.i, J2.e, J2.β, J2.η | `x ↦ t`; `f(a)`; β; η. Likewise J3, J4, J5 with the same four suffixes |
| J6.i | `in_s(t)` for `t : J` with `t = a(*)` under φ |
| J6.e | `out_s(u) : J` |
| J6.β, J6.η | `out_s(in_s(t)) = t`; `in_s(out_s(u)) = u` |
| J6.1 | `out_s(u) = a(*)` under φ |
| J8.a1, J8.a2, J8.a3 | reflexivity, symmetry, transitivity of equality of forms |
| J8.b | from `A = B : tp_ℓ`, `tm_ℓ(A) = tm_ℓ(B)` |
| J8.c2 to J8.c5, J8.c7 | the congruence at J2, J3, J4, J5, J7 |
| J8.d, J8.e | the congruence at the extent; T4.2 |
| J8.f | X1-face, X1-η, X1-ext |
| J8.1 | an element of J is an element of J′ when `J = J′` |
| J9.v1, J9.v2, J9.v3 | a variable `x : J`, `i : 𝕀`, `α : 𝔽` has what the context gives it |
| J9.s1, J9.s2, J9.s3 | substitution for `x : J`, for `i : 𝕀`, for `α : 𝔽`, in the middle of a context |
| J9.s4 | a hypothesis `[φ]` is discharged when φ is true |
| J9.q | equals for equals: if `a = a′ : J` the two instances are equal, over `Γ, Γ′[a/x]`; likewise at `i : 𝕀` and `α : 𝔽` |
| J9.w | adding a hypothesis `[φ]` is weakening |
| J9.w2 | weakening by a variable `x : J`, `i : 𝕀` or `α : 𝔽` |

## Section 7

| id | the rule |
|---|---|
| H3.1 | `com` is defined from `coe` and `hcom` (`mk-com`) |
| H4.1, H4.2 | the constants `coe_ℓ`, `hcom_ℓ` |
| H5.1 | `coe r r (i.A) t = t` |
| H5.2 | `hcom r r … = t` |
| H5.3 | `hcom` equals its tube where a face holds |

## Section 8

| id | the rule |
|---|---|
| P1.f, P1.i, P1.e | `Π`; `lam`; `app` |
| P1.β, P1.η | `app(lam(f)) = f`; `lam(app(g)) = g` |
| P3.f, P3.i, P3.e | `Rec`; `rec`, which takes n elements; the n projections |
| P3.β, P3.η | `rec(t̄).f_k = t_k`; `t = rec(t.f₁, …, t.fₙ)` |
| P4.f, P4.i, P4.e | `Ext`; `elam`; `eapp` |
| P4.β, P4.η | `eapp(elam(f)) = f`; `elam(eapp(e)) = e` |
| P4.q | the constants at φ and at ψ are one when `φ = ψ : 𝔽` over the bound dimensions |
| P6.f | `V`, with P6.1 `V = A` under `r = 0` and P6.2 `V = B` under `r = 1` |
| P6.i | `vin`, with P6.3 `vin(u, v) = u` under `r = 0` and P6.4 `= v` under `r = 1` |
| P6.e | `vproj`, with P6.5 `vproj(t) = e.0(t)` under `r = 0` and P6.6 `= t` under `r = 1` |
| P6.β, P6.η | `vproj(vin(u, v)) = v`; `t = vin(t, vproj(t))` |
| P7.f | the composite F, with P7.1 `F = A` under `r = s` and P7.2 `F = B(s)` under φ |
| P7.i | `box`, with P7.3 `box(u, u₀) = u₀` under `r = s` and P7.4 `= u` under φ |
| P7.e | `cap`, with P7.5 `cap(t) = t` under `r = s` and P7.6 `= coe^{s⇝r}_{i.B} t` under φ |
| P7.β, P7.η | `cap(box(u, u₀)) = u₀`; `t = box(t, cap(t))` |
| HΠ.1, HΠ.2 | the block "The Kan equations": `coe` at Π; `hcom` at Π |
| HR.1, HR.2 | the same block: `coe` at records; `hcom` at records. They are row M6 |
| HE.1a, HE.1b | `coe` at `Ext` where φ is not false for fresh `ī`; where it is |
| HE.2 | `hcom` at `Ext` |
| HT.1, HT.2 | `coe` at `Type ℓ` is the identity; `hcom` at `Type ℓ` is P7's former |
| Δ1.1, Δ1.2 | the constant `d{ℓ̄} : J[ℓ̄]`; the equation `d{ℓ̄} = t[ℓ̄]` (δ) |
| Δ6.1, Δ6.2 | the constant `f{ℓ̄} : {J ∣ ψ ↪ a}[ℓ̄]`; the shape rule: ψ is a conjunction of symbols |
| Δ2.1, Δ2.2 | the typing of `let`; `let x : J = t in u = u[t/x]` |
| Δ2.3, Δ2.4 | the typing of `the`; `the J t = t` |
| Δ2.5, Δ2.6 | `let x : J = t in J′` is a form; it equals `J′[t/x]` |

Rows with one rule each need no suffix: F1 to F7, I1, C1, C5, L1, L3 to L6, T2, T3, T6, H1, H2, H6, P2, P5, R1 to R7, K0 to K6, K11, K12, K14, K15, D1 to D26, C9, C10, Δ7. So do R8 to R13, K7 to K10, K13, Δ3a and Δ4a. The rows M, S, BT, N, E, G, HV, HU and EQ of the two other files state one rule each, with these exceptions. M6 states two equations, which are HR.1 and HR.2 above. B1 to B6 each name a row of the grammar (17.3) and a clause of the dependent reading (19.2): write B1ᴰ to B6ᴰ for the clauses. G5 is an abbreviation, set before G's table.

## Fixtures by row

From a row to the committed programs that hold it, and back. The area `theory` of `fixtures/` holds core texts written for the rows. A name begins with the chief row it holds (`G1HcomGoesUnderASharedConstructor`; `fixtures/README.md` has the spelling and the few exceptions), and the file's second line names all of them, down to the rule inside a row: `-- theory: G1, M5, S10, R13`. It stands below at each. Most state one equation, or one extent, at GENERIC dimensions, cofibration variables and level parameters, written out by hand from the row. Fixtures of the older areas are listed where they hold a row already, as a rule at most three a cell. A name in the notes is the definition meant in such a fixture.

- *Accepted:* the row's equation or formation, as the row states it.
- *Refused:* the same with one premise broken, or an equation that the text says AnTT does NOT have. A fixture of the area says what was broken on its `-- twin:` line, or in its comment. Where an older fixture's name does not say it, the notes do, in their order.
- Every gate runs all of them (`fixture_gate`). The text front end answers 22 of the refused ones before the kernel is asked (`Parse`, `UnboundName`, `NotStrictlyPositive`), the cases of positivity at S3 to S5 among them: where an item names itself or a later one, `crates/antt-text/tests/doors/an_own_item_is_not_in_view.rs` asks the kernel. The reference checker, which is not published, ran them, with mutants of each, before every change to a kernel.
- `crates/antt/tests/theory_index.rs` holds the two tables to the files: every name exists, and the tables and the `-- theory:` lines agree.

### Sections 2 to 13

*What has none* (counted once: 235 rules, by the ids above with T1, P8 and Δ3 to Δ5).
- *Not in the table, 26.* Nine that no raw program can hold: F1 to F5 and F7 are the framework's own; C2.1, since every raw proof is `*`; L3, a constant with no raw form; J9.w2, which no text can break. K0 to K6, K11, K12, K14 and K15 are claims about the kernel (section 11 says what tests them). HR.1, HR.2, P8, Δ3 and Δ4 are held in the second table: as M6; as S, N, E and G; as Δ4a. D24 has no fixture: one would pin a budget, not the theory.
- *In the table with neither an accepted nor a refused fixture:* J8.a1, reflexivity of the equality of forms, which every `λ x. x` leans on.
- *With no accepted fixture:* D3, which only takes away.
- *With a premise that a raw text could break and no refused fixture:* none known. (J9.v1 to J9.v3 are refused by the two front ends, as an unbound name.) The rows were not read again for missed premises.
- *Erased, so held only by an instance:* T1, T1.f, T4.2, J8.e (`tm` and T4's equation); H3.1 (`com` is no raw term: it stands written out); C5 and D13 (no raw ∀); F6, J8.a2 and J8.a3 (laws of a relation).

| rows | accepted (`fixtures/accept/`) | refused (`fixtures/reject/`) | notes |
|---|---|---|---|
| F6 | `cubical/PartialElementsEqualUnderTheirFace`, `cubical/StuckCoercionsOfTwoDifferentArgumentsTwin`, `cubical/NestedSubstitution` | `cubical/StuckCoercionsOfTwoDifferentArguments` | instances only: transitivity (`nt`, `tm`, `nm`), a congruence, stability under substitution. That the decided relation has the three laws is K5. Refused: a congruence whose premise fails |
| I1 | `cubical/Fillers`, `cubical/BinderEta`, `cubical/ANumberOverOneWhereADimensionIsWantedTwin` | `cubical/RecordIntervalField`, `cubical/DeadPartialElementHoldsIntervalLive`, `cubical/ANumberOverOneWhereADimensionIsWanted` | `coeFill`: 0, 1 and a variable as ends and as arguments; `dimArg`. Refused: 𝕀 as the type of a field; 𝕀 as an element; the number 2 as an end (`Parse`) |
| C1 | `cubical/ProofSortOfSomethingThatIsNoCofibrationTwin` | `cubical/ProofSortOfSomethingThatIsNoCofibration` | refused: `[x]` for x an element of a type |
| C3.1 | `theory/J0FromFalsehoodAnything`, `theory/J0FromTwoEndsOfOneDimensionAnything`, `theory/J4Beta`, `theory/J9CongruenceAtACofibrationArgument`, `theory/J9CongruenceAtTheFaceOfAStuckHcom`, `theory/P4AnEquationRespelled`, `cubical/ProofSortsOfTwoCofibrationsTwin`, `cubical/CofibrationsAsArgumentsTwin`, `cubical/BinderEta` | `theory/C3EntailmentOneWayOnly`, `theory/J0NotFromEquationsThatCanHoldTogether`, `theory/J9ACofibrationArgumentAndAWeakerOne`, `theory/J9AStuckHcomWithATubeAgainstOneWithNone`, `theory/J9AStuckHcomWithNoTubeAgainstOneWithATube`, `theory/J9StuckHcomsTheFirstOnAStrongerFace`, `theory/J9StuckHcomsTheSecondOnAStrongerFace`, `cubical/ProofSortsOfTwoCofibrations`, `cubical/CofibrationsAsArguments` | `cofArg`, `cofArgTop`. Refused there: neither entails the other |
| C4.1, J0.4b | `theory/J0AnEquationOfDimensionsTurnedRound`, `cubical/TermWhereAProofBelongsTwin` | `cubical/PartialOutsideItsFace` | there at `0 = 0`. Refused: `i = 0` at a generic i |
| J0.2a | `theory/J0AnEquationOfADimensionWithItselfAndTop`, `cubical/TermWhereAProofBelongsTwin` | `cubical/PartialOutsideItsFace` | there at `0 = 0`. Refused: `i = 0` at a generic i |
| C4.2, J0.4a | `theory/J0AnEquationOfDimensionsTurnedRound`, `theory/J0FromTwoEndsOfOneDimensionAnything`, `cubical/StuckCoercionsToTwoDifferentEndsTwin`, `cubical/BinderEta`, `cubical/CofibrationLogic` | `cubical/StuckCoercionsToTwoDifferentEnds` | `dimArg`; `diag`, `chain`. Refused: the same equation without the hypothesis `i = j` |
| C5, D13 | `universe/CoeAtACompositeWrittenOut`, `universe/CoeCompositeCofibrationVariableTube` |  | no raw term writes ∀. The operation shows only in `coe` at a composite: rows HU2 and 16.2 |
| C6.1, J0.5a | `theory/J0AConjunctionFromBoth`, `cubical/CofibrationLogic` | `theory/J0AConjunctionFromOneOnly`, `cubical/ConjunctiveTubeHalfTrue` | `inst2`. Refused there: one conjunct of a tube's face is true, and the composite is taken for its tube |
| C6.2, J0.5b, J0.5c | `theory/J0BothFromAConjunction`, `cubical/CofibrationLogic`, `cubical/Partial` |  | `chain`; `letPartial` |
| C7.1, C7.2, J0.6a, J0.6b | `theory/J0ADisjunctionFromEither`, `theory/J0ADisjunctionFromItsFirstDisjunct`, `theory/J0AtOneEndOfADimensionTheDisjunctionOfBothEnds`, `cubical/CofibrationLogic` | `theory/J0ADisjunctionFromNeither`, `theory/J0TheTwoEndsAreNotTheWholeInterval` | `comm`. Refused: under a third variable; `i = 0 ∨ i = 1` of a variable i, with nothing assumed |
| C8.1, C8.2, D23 | `theory/C8TopAndBottomAreTheTwoEquations`, `cubical/CofibrationsInTypes` |  | `c1`, `c3`. A definition: no premise |
| C9, D25 | `sealed/ASymbolIsACofibration`, `sealed/ASymbolOnATubeAndInASystem`, `sealed/ADeadTubeUnderASymbol`, `sealed/ASymbolWithADottedName` | `sealed/AnotherSymbolUnfoldsNothing`, `sealed/ADefinitionHasNoSymbol`, `sealed/ASealedConstantHasNoSymbol`, `sealed/ASymbolsNameIsNoTerm`, `sealed/TwoSymbolsAreTwoCofibrations`, `sealed/ASymbolIsNotTrue`, `sealed/TheSymbolOfANameThatIsNotAdmitted`, `sealed/TheSymbolOfADataType`, `sealed/ASymbolUsedAsATerm`, `sealed/ASymbolInAnExtensionTypesFace`, `sealed/ASymbolInAConstructorsFace`, `sealed/ASymbolOnATubeInAConstructorsFace` | accepted: an atom of 𝔽, equal to itself, under `∧` and `∨`, as a face. Refused: the symbols are independent, and none is true; of what is no declared symbol; where only a term or the former's own dimensions may stand |
| C10 | `sealed/ASymbolEntailsItsBound`, `sealed/TheOrderOnSymbolsIsTransitive`, `sealed/ASymbolAbsorbsWhatItEntails`, `sealed/TheOrderHoldsInASystemsFace`, `sealed/ABoundOfSeveralSymbolsAndTop` | `sealed/TheOrderOnSymbolsGoesOneWay`, `sealed/ASymbolWithoutABoundEntailsNothing` | accepted: a face that is the symbol alone; two steps; `∧` and `∨` with what it entails; in a system's face. Refused: from the bound to the symbol; with no bound declared |
| Δ7 | `sealed/ABoundOfSeveralSymbolsAndTop`, `sealed/ASymbolWithADottedName` | `sealed/ABoundWithADisjunction`, `sealed/ABoundThatIsFalse`, `sealed/ABoundThatNamesItsOwnSymbol`, `sealed/ASymbolDeclaredTwice`, `sealed/TheSymbolOfANameThatIsNotAdmitted` | accepted: `⊤`, `∧`, no bound written. Refused: another shape; a symbol not yet declared, its own too; a name taken |
| L1 | `theory/J5UnderFalsehoodTheEmptySystem`, `theory/L1AnyTwoElementsUnderFalsehoodAreEqual`, `cubical/EmptySystemInALivePositionTwin`, `cubical/CofibrationLogic` | `theory/J5NoElementOfTheEmptyTypeByAssumingFalsehood`, `cubical/EmptySystemInALivePosition`, `cubical/EmptySystemUnderAConsistentFace` | `absurd`, `absurd2`. Refused there: `[]` where ⊥ does not hold |
| L2.f | `cubical/Partial`, `cubical/SplitFirstAndThirdComponentsDisagreeTwin`, `cubical/CofibrationLogic` | `cubical/UncoveredSplit`, `cubical/OverlapDisagrees`, `cubical/SplitFirstAndThirdComponentsDisagree` | `endpoints`, `joinPartial`; `three`. Refused: the faces do not cover; two components disagree where both faces hold; the first and the third do |
| L2.1 | `theory/L2TheSplitIsItsComponentWhereAFaceHolds`, `cubical/PartialTypeSplit`, `cubical/SystemOfTypes` | `theory/L2NotTheComponentOfAnotherFace` | `useAt0`; `codAt0`: at a constant end |
| L2.2 | `theory/G1ATubeGivenByCases`, `theory/L2EtaOfASplit`, `theory/L4ASplitOfTermsInItsStead`, `cubical/PartialTypeSplit`, `cubical/ReadBackSplitsADisjunctiveHypothesis` |  | `splitFunEta`. No premise beyond the cover (L2.f) |
| L2.3 | `theory/G1ATubeGivenByCases`, `theory/L4ASplitOfTermsInItsStead`, `cubical/DisjunctiveTubes`, `cubical/HcomPiPath` | `theory/J9EliminatedStuckHcomsWithOtherFirstTubes`, `theory/J9EliminatedStuckHcomsWithOtherSecondTubes`, `theory/J9StuckHcomsWithOtherFirstTubes`, `theory/J9StuckHcomsWithOtherSecondTubes`, `cubical/PartialElementsDisagreeingOnOneFace` | `sameTubes`; `samePa2`: the tubes of two stuck compositions, not two written splits. Refused there: equal under `i = 0`, not under `i = 1` |
| L4 | `theory/L4ASplitOfTermsInItsStead` | `theory/L4NoSplitOfDimensions` |  |
| L5 | `cubical/PartialTypeSplit`, `cubical/SystemOfTypes` | `cubical/SystemOfTypesUniverses`, `cubical/SystemOfTypesOneSort`, `cubical/SystemOfTypesLevel` | `TS`, `elt`; `cod`, `dom`. Refused: components at two levels that overlap; one component at two levels; the split taken to be a level lower |
| L6 | `theory/L1AnyTwoElementsUnderFalsehoodAreEqual`, `theory/X1ElemASplitAtAProduct`, `cubical/SystemOfTypes` | `cubical/SplitComponentWrongType` | `pre`: a split of elements at a split form. Refused there: a component of another type |
| X1-elem | `theory/X1ElemASplitAtAProduct`, `cubical/SystemOfTypes` | `theory/X1ElemAComponentAtTheOtherFacesForm`, `cubical/SplitComponentWrongType` | `pre`: a split of elements at a split form. Refused there: a component of another type |
| X1-form, J7.f | `cubical/SystemOfPretypesWithTwoLiveComponents`, `cubical/SystemOfTypes` | `cubical/SystemOfTypesUncovered`, `cubical/SystemOfTypesOverlapDisagrees`, `cubical/SystemOfTypesIntervalComponent` | refused: no cover; the components disagree where they overlap; a component that is no form |
| X1-face | `theory/X1FaceASplitFormIsItsComponentWhereTheFaceHolds`, `cubical/PartialElementsOfTwoTypesTwin` | `theory/X1FaceNotTheComponentOfAnotherFace` | there the component is a type |
| X1-η | `theory/X1EtaAFormIsTheSplitOfItself` |  | no premise beyond the cover |
| X1-ext | `theory/J8CongruenceAtASplitForm`, `theory/X1ExtFormsEqualUnderEachFace`, `cubical/SystemOfTypes` | `theory/X1ExtFormsThatDifferUnderOneFace` | `dom`: two splits of types in another order |
| J8.c7 | `theory/J8CongruenceAtASplitForm` | `theory/X1ExtFormsThatDifferUnderOneFace` |  |
| T1, T1.f, T4.2, J8.e | `core/LevelPolymorphism` |  | `id`. `tm`, and with it the equation, is erased: a raw program shows only that a variable of `Type α` stands where a form is asked |
| J1.f, R2 | `core/LevelPolymorphism` | `theory/J1OnlyATypeHasElements`, `cubical/SubtypeOfSomethingThatIsNoType`, `cubical/SystemOfTypesTermComponent` | refused there: an element of a data type as a subtype's base; an element of A as a component of a system of types |
| T2, T3 | `signatures/RecordAboveItsFields`, `core/LiftWithEtaFromStructuralFormers` | `theory/T3ATypeIsAtOneLevelOnly`, `core/TypeInType` | accepted: what AnTT has instead of a lift, a declared record and a structural one |
| T4.1 | `core/TypeInTypeTwin`, `core/UniverseLevels` | `core/TypeInType`, `core/IllTypedLet`, `core/InstantiateTooSmall` | `Up`; `same` |
| T5.1 | `core/UniverseLevels`, `core/LevelTooLargeTwin`, `core/ANumberTooLargeToReadTwin` | `core/LevelTooLarge`, `core/LevelInstantiateMaxArg`, `core/ANumberTooLargeToRead` | refused: a numeral over 2²⁴, which is the kernel's limit and not the theory's; one too large to be read at all (`Parse`) |
| T5.2 | `core/UniverseLevels`, `core/OneDefinitionAtTwoLevelsIsNotOneTypeTwin` | `theory/T5LevelsThatDifferUnderSomeAssignment`, `core/OneDefinitionAtTwoLevelsIsNotOneType` | `coerce`, `acu` |
| T5.3 | `theory/T5SubstitutionOfALevel`, `core/UniverseLevels`, `core/TypeInTypeTwin` |  | `same`, `acu`; `Up`. A definition: no premise |
| T5.4 | `signatures/UniverseTooSmallTwin` | `signatures/UniverseTooSmall`, `signatures/RecordUniverseTooSmall` | only Δ3 and Δ4 ask `≤` |
| T5.5 | `theory/T5SubstitutionOfALevel`, `core/LevelPolymorphism`, `eliminators/MotiveLevelParam` | `core/InstantiateTooSmall` | `idid`, `constTypes`: at closed levels |
| T5.6 | `core/LevelPolymorphism` | `core/ALevelParameterDeclaredTwice`, `signatures/ADataTypesLevelParameterDeclaredTwice` | no premise of its own that a raw text can break but that the names be distinct (`Parse`): T5.2 speaks of every assignment already |
| T6 | `theory/H1HcomLandsInItsExtent`, `theory/H2CoeLandsInItsExtent`, `cubical/KanIdentities` | `cubical/CoeAtALine`, `cubical/HcomAtSubtype`, `cubical/SystemOfPretypesNotKan` | refused: what is no type has neither operation |
| J0.c1, J0.c2, J0.c3, J0.c4, J0.c5 | `cubical/BinderEta` |  | a binder of each kind. `Γ ⊢ J form` is J1.f to J7.f |
| J0.1 | `theory/J0AHypothesisIsTrue`, `cubical/BinderEta`, `cubical/TermWhereAProofBelongsTwin` | `theory/J0AnotherHypothesisIsNotThisOne`, `cubical/PartialOutsideItsFace`, `cubical/TermWhereAProofBelongs` | `etaP`. Refused there: no hypothesis at all; a term where `*` belongs |
| J0.p | `theory/J0AHypothesisIsTrue`, `theory/J0AnEquationOfADimensionWithItselfAndTop`, `cubical/BinderEta`, `cubical/TermWhereAProofBelongsTwin` | `theory/J0AnotherHypothesisIsNotThisOne`, `cubical/PartialOutsideItsFace`, `cubical/TermWhereAProofBelongs` | `etaP`. Refused there: no hypothesis at all; a term where `*` belongs |
| J0.2b | `theory/J0AnEquationOfADimensionWithItselfAndTop`, `cubical/CofibrationLogic` |  | `topc` |
| J0.3 | `cubical/CofibrationLogic` | `theory/J0AConjunctionFromOneOnly` | `comm`, `absorb`, `distrib`. Its premise is C3's. Refused: φ is true, and `φ ∧ ψ` entails it and is not equal to it |
| J0.7a | `cubical/CofibrationLogic` | `theory/J0CasesNeedEveryCase` | `absorb` is the rule with χ = φ; `distrib` |
| J0.7b | `theory/J0FromFalsehoodAnything`, `theory/J0FromTwoEndsOfOneDimensionAnything` | `theory/J0NotFromEquationsThatCanHoldTogether` | raw text under ⊥ is not typed (R3, "No visit"): the rule shows only in an entailment. Refused: two equations that can hold together, where the accepted fixture has the two ends of one dimension |
| J2.f, J2.i, J2.e | `cubical/FunctionsOnCofibrationsDifferInTheirCodomainsTwin`, `cubical/PartialTypesDifferInTheirCodomainsWhereTheFaceHoldsTwin` | `cubical/FunctionsOnCofibrationsDifferInTheirCodomains`, `cubical/PartialTypesDifferInTheirCodomainsWhereTheFaceHolds`, `cubical/HcomAtPartialPi` | refused: an argument at another form (twice); `hcom` at a product, which is no type |
| J2.β | `theory/J2Beta` |  |  |
| J2.η | `theory/J2Eta` |  |  |
| J3.f | `theory/J8CongruenceAtALine`, `cubical/EtaPiInterval` | `cubical/AscriptionToAUniverseOfALine` | refused: the line taken for a type (P2) |
| J3.i | `theory/J3Beta`, `cubical/EtaPiInterval` | `cubical/TermBinderAtTheInterval`, `cubical/DimensionAbstractionAgainstALineType` | refused: a λ over a term; `⟨i⟩`, which is `elam` |
| J3.e | `theory/J3Beta` | `theory/L4NoSplitOfDimensions` | refused: a split where the dimension belongs (L4) |
| J3.β | `theory/J3Beta` |  |  |
| J3.η | `cubical/BinderEta`, `cubical/EtaPiInterval` |  | `etaI` in both |
