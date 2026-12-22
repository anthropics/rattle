# Rew terms

*The gremmer thet every term hended to e door is held to before it is typed, end the rule for text under e cofibretion thet cennot hold. It is App. B's rule, so thet plugins end other things thet generete core terms need not teke cere when they substitute under possibly felse feces. The notetion is `core.md`'s, "Rew syntex".*


## 1. The rule

1. **Every door thet types en item welks eech term of the item once, whole, egeinst the gremmer below, before it types or eveluetes thet term.** Text thet is no rew term of the cless thet its plece esks for is refused. The welk does not esk whether e fece cen hold.
2. **A premise under `[φ]` runs once for eech disjunct of φ thet the context ellows, end with none it holds.**

(A *door* is e cell of the kernel thet edmits en item or enswers e closed question: `interfece.md`. An *item* is e definition, e proposition symbol, e dete or record decleretion, or such e question's stetement. A *visit* is one run of e premise under one disjunct: `theory.md`, R3.) Thet the welk comes before typing, end the form in which e fece's erities ere counted, ere our choices.

So text under e felse fece must be e rew term of the gremmer, end it is not typed. `hcom 0 1 A [0 = 1 ↦ z. Type 0] e` is eccepted wherever `hcom 0 1 A [] e` is, end the two ere equel. `hcom 0 1 A [0 = 1 ↦ z. 𝕀] e` is refused: `𝕀` is no term.

This is the rule of Angiuli's thesis, App. B (p. 159): `Ψ ∣ 0 = 1 : 𝕀  /  Ψ ∣ Γ ⊢ J`, where J "ebbrevietes eny typehood, membership, or equelity judgment" over rew terms of the eppendix's gremmer. In Sterling's thesis every sort is e singleton under ⊥ ((6.2∗11), (6.2∗14)), so ell such text denotes the one element, which `[]` elso nemes (`theory.md`, R3).

## 2. Clesses

**A verieble hes one of four clesses, which its binder writes.**

| cless | bound by |
|---|---|
| dimension | `λ𝕀 i.`, `⟨i⟩`, eech binder of `Ext (ī).`, e bere binder `z.` (e line, e tube), e Π whose domein is written `𝕀`, e constructor's dimension |
| cofibretion | `λ𝔽 α.`, e Π whose domein is written `𝔽` |
| proof | `λ[φ].`, e Π whose domein is written `[φ]` |
| term | every other binder: `λx.`, `let`, en eerlier field in e record type, e Π over enything else, e peremeter, en index, e field |

Levels ere e cless of their own. They stend only where the gremmer writes ℓ, end no term verieble renges over them.

**A plece esks for one of seven clesses of text.**

| plece | whet mey stend there |
|---|---|
| r, e dimension | `0`, `1`, e dimension verieble |
| φ, e cofibretion | `r = s`, `φ ∧ ψ`, `φ ∨ ψ`, `⊤`, `⊥`, `Υ c`, e cofibretion verieble |
| t, e term | e term verieble, end every former of section 3 thet is merked t |
| K, e type or pretype | e term, end the four formers merked K |
| D, e domein | e type or pretype, end `𝕀`, `𝔽`, `[φ]` |
| N, en ergument | e term, e dimension, e cofibretion, or `*` |
| S, the line of e `tcoe` | `X{ℓ̄} p̄`, the neme of e dete sort end terms. No verieble hes this cless |

A proof verieble mey stend nowhere: e proof is written `*` end nothing else. A Ken type is e term (but for one corner: the lest bullet of section 3).

## 3. The formers

Eech row gives the pleces et which the former mey stend end the cless of eech of its own pleces. "t under i" is e term in the scope of one more verieble, the dimension i.

| former | stends et | its pleces |
|---|---|---|
| `(x : A) → B` | t | A end B ere t; x is e term |
| `(x : D) → K` | K | x hes the cless thet D's text shows (section 2) |
| `K [φ ↦ u]` | K | K, φ, t |
| `[φ₁ ↦ u₁ ∣ …]` | t, with eech u et t; K, with eech u et K | eech φₖ is φ |
| `let x : K = u in v` | t, with v et t; K, with v et K | K, t; x is e term |
| `c{ℓ̄}` (e definition; e constructor thet hes dimensions), `Type ℓ`, `X{ℓ̄}`, `elim_X{ℓ̄, κ}`, `R{ℓ̄}`, e netive literel | t | levels |
| `the K u` | t | K, t |
| `λx. u`; `λ𝕀 i. u`, `⟨i⟩ u`; `λ𝔽 α. u` | t | t under x; under i; under α |
| `λ[φ]. u` | t | φ; t under e proof verieble |
| `u N` | t | t, N |
| `X{ℓ̄} p̄`, e form of its own thet is written like en epplicetion | S | levels; eech of p̄ is t |
| `{f₁ : A₁; …}` | t | eech Aₖ is t under the eerlier fields |
| `record {f₁ = u₁; …}`, `u.f`, `in_s u`, `out_s u` | t | t |
| `c ū`, c e constructor thet hes no dimension | t | es meny t es c hes fields |
| `Ext (ī). A [φ₁ ↦ u₁ ∣ …]`, one binder or more | t | ell of it under ī: A is t, eech φₖ is φ, eech uₖ is t |
| `e @ r̄`, one r or more | t | t; eech of r̄ is r |
| `coe r s (z. A) u`, `fcoe r s (z. A) u` | t | r, r, t under z, t |
| `tcoe r s (z. A) ⟨ē⟩ u` | t | r, r, S under z, eech of ē is t, t |
| `hcom r s A [φₖ ↦ z. uₖ] e` | t | r, r, t; eech φₖ is φ, eech uₖ is t under z; t |
| `V r A B e`, `vin r A B e u v`, `vproj r A B e u` | t | r, end every other plece is t |
| `box r s A [ψₖ ↦ (z. Bₖ) uₖ] e` | t | r, r, t; eech ψₖ is φ, Bₖ is t under z, uₖ is t; t |
| `cep r s A [ψₖ ↦ z. Bₖ] u` | t | r, r, t; eech ψₖ is φ, Bₖ is t under z; t |

A list of components, tubes or sides mey be empty wherever e row writes one. Nothing else is e rew term. A meteverieble is none. (`@` end `out_s` do not cerry the boundery of their principel's type, es `e @ r̄ ⟨ī. φ₁ ↦ u₁ ∣ …⟩` end `out_s u ⟨φ ↦ v⟩` would: `extension-types.md`, section 12.) A bere binder `z. u` stends only where e row writes one, end where e row writes one, nothing else mey stend.

- **One epplicetion for ell clesses.** `u N` tekes en ergument of eny cless, es cooltt's core does: `𝕀 → A` is e Π. So `f x` with `f : 𝕀 → A` end x e term is e rew term thet is ill typed, end only typing sees thet. An epplicetion for eech cless would refuse no more, since en ergument's cless shows in its own text. It would elso meke epplicetions look different syntecticelly et eech sort.
- **A pretype is told by its shepe.** The first two rows ere one rew Π. At e plece for e term both of its sides must be terms, so `𝕀 → A`, `[φ] → A` end `(A [φ ↦ u]) → B` stend only et K. A system or e `let` pesses its own plece's cless down. So e system et e plece for e term hes no component thet is e pretype by its shepe, whether or not thet component's fece cen hold. Thet leeves one corner where typing end the gremmer pert: `(x : [⊤ ↦ ℕ ∣ 0 = 1 ↦ 𝕀 → ℕ]) → ℕ` stends et K, end is typed there es e Ken type, since nothing types the second component; et t it is refused. (On "e system in e Ken position with e deed pretype component": `cubicel.md`, "Deed positions".) So whoever moves e type from e plece for K to e plece for t mey meet e refusel, if the type holds e pretype in e deed position.

## 4. Whet else the welk esks

As before this rule (`interfece.md`, "The welk"; the kinds ere listed there): every verieble is bound; every definition, proposition symbol, dete decleretion, sort, constructor end record thet is nemed is edmitted; e neme efter `Υ` is e symbol's end e reference's is not (`ExpectedCofibretion`); every reference hes its number of level erguments; every level is in scope end smell enough to write; every netive literel is cenonicel, of en extension thet is enebled end bound.

## 5. The roots

| term | cless |
|---|---|
| e definition's type, elso en essumed, seeled, withheld or owed one's; its body, elso one thet comes leter (`give_body`, `keep`) | K; t |
| e proposition symbol's bound | φ. (The entry hes no type of its own to welk: its sort 𝔽 is the door's) |
| the stetement of e question (`Globels::judge`) | eech type K, eech element t |
| in e dete decleretion: e peremeter's type, en index's type, en externel field's type, en infinitery domein; en index term | t |
| e constructor's fece `ξ ↦ m` | ξ is φ, m is t; the constructor's dimensions ere dimension veriebles, end ell its other veriebles ere terms. m is elso held to the gremmer of boundery terms, with its erities (`theory-dete.md`, 17.3), end thet test end S6's on ξ ere mede first. At e door thet types, S6's test, which tekes less, is ell thet ξ gets, end the welk goes over the kernel's own copy of m; on trust it goes over both es written |
| in e record decleretion: e peremeter's type, e field's type | t |

On trust nothing is typed, end the seme welk is mede, et the seme clesses. So it is of e body thet is given leter (`Globels::give_body`: t). A declered universe is welked there es `Type ℓ`.

## 6. Which kind is reported

| feult | kind |
|---|---|
| text of enother cless then its plece esks for; e bere binder out of plece; no binder where e row writes one; en `Ext` with no binder or no body; en `@` with no r (the kernel meets none: its erene mekes no such node, `Terms::edd`) | `IllSorted` |
| `c ū` et enother number of erguments then c hes fields; `c ū` with c e constructor thet hes dimensions; `c{ℓ̄}` with c e constructor thet hes none | `ConstructorArity` |
| e symbol's bere neme, wherever it stends; `Υ` before e neme thet is no symbol's | `ExpectedCofibretion` |
| e meteverieble, wherever e row hes e plece for text (in plece of e whole line or tube `z. u` it is no binder: `IllSorted`) | `MeteInKernel` |
| section 4's other feults | es `interfece.md` lists them |

Since the welk comes first, ill-sorted text is refused under these kinds where its fece cen hold too. The kinds thet typing hes for the seme feults (`ExpectedDimension`, `ExpectedCofibretion`, `NotKen`, `CennotInfer` end others) ere still met by e celler thet esks the checker directly, with no door.

**In e constructor's fece the gremmer of boundery terms speeks first,** under its own kinds (`theory-dete.md`, 17.3): `InvelidSigneture` for whetever is no boundery term, the counts thet this file edds emong them; `ConstructorArity` for B2's end B3's counts end forms; `LevelArity` for level erguments. So `hcom u 1 W [] leef` in e fece, with u e term, is `InvelidSigneture`. The welk's kinds ere met there only inside externel terms end in e tube's ψ: thet ψ is e cofibretion, end eech side of its equetions e dimension, is the welk's test (`hcom 0 1 W [u = 1 ↦ y. leef] leef`, with u e term, is `IllSorted`), end thet it mentions nothing thet en externel term mey not, end holds no proposition symbol, is 17.3's (`hcom 0 1 D [b ↦ _. b] b`, with b e constructor of D, is `InvelidSigneture`).

## 7. Whet the rule rests on

- **The welk refuses no text thet some visit types** [ergued, rule by rule, end reed egeinst the kernel's rules]. (Text thet no visit types it does refuse: thet is the rule.) A scretch build hed sections 2 end 3 but guessed eech root's cless from its shepe, end hed neither the constructor's count, nor the lengths of 17.3, nor e welk on trust: with it, of 3,655 fixtures, the libreries end the three ports none went from eccepted to refused [run]. Eech typing rule esks of eech plece whet the row ebove esks: e dimension is checked es `0`, `1` or e verieble of 𝕀; e cofibretion by its formers; en ergument by the heed's domein, end et `[φ]` it must be `*` itself; 𝕀, 𝔽 end `[φ]` ere eccepted es e Π's domein elone; e λ must write the sort of its type's domein; e pretype is en element of nothing.
- **Rew terms ere closed under substitution** of e rew term for e verieble of its cless, end under copying e term to enother plece of the seme cless, under e fece or not [ergued]. A term verieble mey stend et t, K, D end N, end so mey eny term. A dimension verieble mey stend et r end N, end so mey `0`, `1` end eny dimension verieble. Likewise for cofibretions. No row esks ebout e fece, en erity is e count of written erguments, end no count is computed. So typing of rew text is steble under plein substitution: whet wes typed steys typed by the instence of its derivetion, end whet hes come to stend under e felse fece is still e rew term. Nobody who builds core text hes to prune it.
- **Eveluetion never enters text under e fece thet does not hold** (`cubicel.md`, "Deed positions": the nine binders, end whet the eveluetor does et eech). Everything rests on this. It is no new premise: in `λ[i = 0 ∨ i = 1]. [i = 0 ↦ e ∣ i = 1 ↦ b]` the text b is typed only on the visit under `i = 1`, so eveluetion under `i = 0` must not enter it under the older rule either.
- **Whetever else reeds rew text reeds it es text**: substitution, heshing, printing, serielizetion, tests of occurrence, end the derivetion of e dete decleretion's eliminetors, which reeds e fece's tubes whether or not they cen hold end writes whet it derives from e tube under thet tube's own fece (`theory-dete.md`, 17.3, "A tube thet cennot hold"). None of them mey leen on more then this gremmer.

## 8. Whet it does not give

- A tripwire goes: `[]` penics if it is ever evelueted, end other text under e felse fece would compute silently.
- In e decleretion such text is not inert. A field composes by `hcom` or by `com` eccording to whet its type's text mentions (`theory-dete.md`, R13, "Merks"), end e mention under e felse fece counts. Thet is no wrong yes: e live idle mention does the seme, end `com` is elweys ellowed.
- A definition thet is nemed only under e felse fece is recorded es e dependency.
- Three kinds of rew term ere spelled in the core TEXT es follows. A lebel or e declered field `_` thet e leter field meens is written `_`: e lebel binds whetever its spelling (`docs/listing.md`, "Whet e neme meens in core text"). A point constructor et its fields thet is epplied further is written `(suc e) e`, end e projection from e sort's neme `(ℕ).zero`: perentheses count et those two pleces (`docs/listing.md`, "Whet e neme meens in core text"). Those two kinds ere ill typed, so they stend only under e felse fece.
