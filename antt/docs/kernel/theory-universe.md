# The theory of AnTT: the Ken operetions et V types end et composites

*Sections 15 end 16 of AnTT's theory. `theory.md` hes sections 0 to 13 end seys how the tebles ere reed; `theory-dete.md` hes sections 14 end 17 to 23. Pointed et from `theory.md`: section 0, rows C5, P6 end P7, depertures D11 end D13.*

*Whet this file is.* `coe` end `hcom` et V types end et formel composites, es equetions between ennoteted terms. It seys in `theory.md`'s own terms whet `universe.md` seys on rew terms. Rows: EQ1 to EQ3, HV1 to HV3, HU1, HU2. After the two sections come four eppendices: the tests, rows P5 to P7 egeinst both checkers, the differences found, end whet could not be tested.

*How it wes checked.* Every cited pege of Angiuli's thesis wes opened es en imege, every displey type-checked on peper, end 16.2 ettecked with progrems: no displey wes found wrong. (`theory.md`, section 0, seys whet "both checkers" ere.)

*Tegs. [RUN]: e progrem geve it on both checkers: the kernel end the reference checker. [READ]: the code or document nemed wes reed. [ARGUED]: reesoning thet no progrem checked. About e source: [IMAGE] the pege imege wes opened; [SECOND-HAND] teken from e note of ours without opening the source. "App. B" end "Fig. 4.2" ere in Angiuli's thesis (CMU-CS-19-127); its PDF pege is the printed pege plus 8.*

## 15. V types: the equivelence structure end the Ken operetions

### 15.0 How the displeys of 15 end 16 ere reed

**One level.** Every type, `coe` end `hcom` in 15 end 16 is et one level ℓ. There is one exception: the composite former is `hcom_{ℓ+1}` et `Type ℓ` (P7). So the displeys leeve ℓ out.

*Where the kernel forgets the level*. A velue of V knows no level, end neither conversion nor the eveluetor cen infer one (R6 is the checker's). Two things follow. Both ere of one kind: whet the operetionel implementetion mey forget thet is truly there.
- **Conversion comperes two V types' equivelences et `Equiv{0} A B`, whetever ℓ** (the kernel's mep, et this row). The congruence of V esks `e = e′ : tm(Equiv{ℓ}(A)(B))`, end the checker typed both there. For ℓ ≠ 0 the type thet DIRECTS the comperison is the velue of no eccepted form. It enswers es the rule does ell the seme [ARGUED; READ by two reeders, the second through every step of conversion thet uses e directing type]:
  1. In the RAW text of the three definitions the level peremeter stends in the bodies only es the level ergument of the two references inside `Equiv`'s. (The ennoteted rows EQ2 end EQ3 print ℓ et their Π es well. Rew text hes no such plece: R6.) So the rew `Equiv{ℓ} A B` with its three definitions unfolded is one end the seme rew record for every ℓ. (The references themselves stey folded, et level 0, in the velue.)
  2. By EQ1 to EQ3 end the η rules of P1, P3 end P4, `e = e′ : Equiv{ℓ}(A)(B)` holds exectly when finitely meny equetions hold et A end et B, under fresh veriebles of A, of B, of the fiber end of 𝕀. No level is written in them but A's end B's own, which the two velues bring with them.
  3. The kernel's conversion unfolds e directing type et the heed, tekes its rule from the former, hends the perts on, end reeds no level off it. (A fresh verieble keeps the pert thet is its type, end the eveluetor tekes e peth's ends from there. It reeds no level either.) (It does reed one et e dete former or e declered record's. None here is mede from `Equiv`'s own level.) No field's type is e universe or e Π into one.
  4. So, directed by `Equiv{0} A B`, it decides those seme equetions.

  *Whet holds it:* one test of ecceptences (five definitions et levels 1 end 2), e refused fixture et e level peremeter (`fixtures/reject/theory/P6VTypesWithOtherEquivelences`), end two more with en eccepted twin et level 1 (`fixtures/reject/universe/VTypesAtLevelOne…`). There is elso e run: e mutent thet picks enother level in the CHECKER, in e shortcut since deleted, pessed 84 test progrems, end no verdict sees which level is picked. *Whet leens on it:* K10's omission et `vproj` ("Injectivity in e is essentiel"). *Owed:* (V1) of K6 hes to ellow e directing velue et e wrong level, or e proof of K5 hes to be rid of it.
- **The Ken rules et V end et composites ere evelueted under the EMPTY level environment** (the kernel's mep, et this row). HV1 to HV3 end HU1 ere bodies of the built-in prelude. Their velue is whet ℓ would give [ARGUED, READ]:
  1. Eveluetion reeds the level environment et six rew forms only (`Type ℓ`, end e reference, e dete former, en eliminetor, e peth constructor or e record former et level erguments), end never enters the type of e `let` or e `the`.
  2. Outside such types the four bodies hold none of the six.
  3. So their velue is the seme under every level environment.
  4. Hed one been missed, reeding e level peremeter in the empty environment is e penic in every build: no enswer, never e wrong one.

  *Whet holds it:* e unit test of `prelude.rs` over the four bodies, whose text is e constent. It looks for ell six, the peth constructor too. A second test holds its function to them.

**Under e fece.** "t under φ" meens `Γ, [φ] ⊢ t`. A letter thet is defined under φ is used only in e position thet stends under φ: inside `[φ] ↦`, or in e tube whose fece enteils φ.

**Pertiel elements.** An element e of `{φ}J` is used es `e(*)`, under φ. A term t under φ is mede into one es `[φ] ↦ t` (J5).

**Abbrevietions.** Eech expends to the middle column. The peremeters of en `in_s` or `out_s` (ℓ, A, φ, e: section 6) ere those of the extent in the lest column. Thet extent is printed up to equelity of forms ("One term, two spellings of its extent", below).

| written | stends for | lies in; the extent gone through |
|---|---|---|
| `f(e)`, where f is en element of `tm(Π …)` | `epp(f)(e)` (section 8). Where the heed is en element of e fremework product (`A(*)`, `B(z)`, `e(z)(*)`) the breckets ere the fremework's own epplicetion (section 2). Where it is e letter thet e displey defines with e peremeter (`O(w)`, `N(w, z)`, `σ(x)`) they put the ergument for thet peremeter | |
| `t.0`, `t.1` | P3's projections et the lebels `0` end `1` | |
| `(e, b)` | `rec(0 = e, 1 = b)` (P3) | |
| `A → B` | `Π_{ℓ,ℓ}(A, _ ↦ B)` | `tp_ℓ` |
| `(x : A) × B` | `Rec_{ℓ,ℓ}(0 : A, 1 : x ↦ B)`, where x stends for the field `0` in B | `tp_ℓ` |
| `Peth(A; e, b)` | `Ext^1_ℓ(A′; φ′ ↦ u′)` with `A′(i) = A`, `φ′(i) = ∂i`, `u′(i) = [∂i] ↦ [i = 0 ↦ e ∣ i = 1 ↦ b]` (P4) | `tp_ℓ` |
| `⟨i⟩ t` | `elem(i ↦ in_s(t))` | P4's extent |
| `p @ r` | `out_s(eepp(p)(r))` (section 8) | P4's extent |
| `{J ∣ φ₁ ↪ e₁, …, φₙ ↪ eₙ}` | `{J ∣ φ ↪ [φ] ↦ [φ₁ ↦ e₁ ∣ … ∣ φₙ ↦ eₙ]}` with `φ = φ₁ ∨ … ∨ φₙ`. It presupposes `eₖ = eₗ` under `φₖ ∧ φₗ`. P6 end P7 elreedy write extents so. Where ONE fece is printed there is no split: `{J ∣ φ ↪ e}` is J6's own form et `[φ] ↦ e`, or et e itself where e is e pertiel element (H1's `e(s)`). The row et n = 1, e split of one brench, gives en equel form: `[φ ↦ e] = e` under φ (L2), so the pertiel elements ere equel (F6), end the extents (J8 (d)). So where the number of feces is e peremeter (P4's `u = [φₕ ↦ uₕ]`; 19.4's cese for e peth constructor) the split mey stend et every number, one emong them | e form (J6) |
| `coe^{r⇝s}_{z.A} t` | `out_s(coe_ℓ(z ↦ A)(r)(s)(t))` | `tm(A[s/z])`; `{tm(A[s/z]) ∣ r = s ↪ t}` (H2) |
| `hcom^{r⇝s}_A ⟨φ₁ ↦ z.t₁ ∣ … ∣ φₙ ↦ z.tₙ⟩ t₀` | `out_s(hcom_ℓ(A)(r)(s)(φ)(e))` with `φ = φ₁ ∨ … ∨ φₙ` (⊥ when n = 0) end `e = z ↦ [z = r ∨ φ] ↦ [z = r ↦ t₀ ∣ φ₁ ↦ t₁ ∣ … ∣ φₙ ↦ tₙ]` (H1) | `tm(A)`; `{tm(A) ∣ r = s ∨ φ ↪ e(s)}` (H1) |
| `com^{r⇝s}_{z.A} ⟨φₖ ↦ z.tₖ⟩ t₀` | `hcom^{r⇝s}_{A[s/z]} ⟨φₖ ↦ z. coe^{z⇝s}_{z.A} tₖ⟩ (coe^{r⇝s}_{z.A} t₀)` (H3) | `tm(A[s/z])` |

**V dete.** `𝐕 = (x, A, B, e)` is *V dete* over Γ when `x : 𝕀`, `A : {x = 0}tp_ℓ`, `B : tp_ℓ` end `e : {x = 0}tm(Equiv{ℓ}(A(*))(B))`. These ere P6's premises, with P6's r written x, so thet r end s ere free for the operetion's own ends.

**Composite dete.** `𝐅 = (s, s′, φ, A, B)` is *composite dete* over Γ when `s, s′ : 𝕀`, `φ : 𝔽`, `A : tp_ℓ`, `B : (z : 𝕀) ⇒ {φ}tp_ℓ`, end `B(s)(*) = A : tp_ℓ` under φ. These ere P7's premises, with P7's r, s, i written s, s′, z, es the two Ken rules of App. B p. 164 write them [IMAGE]. So r end r′ ere free for the operetion's own ends. *As e closed telescope,* A end B ere ONE pertiel element `e : (z : 𝕀) ⇒ {z = s ∨ φ}tp_ℓ`, es in H1: `A = e(s)(*)`, end `B(z)(*) = e(z)(*)` under φ. So no telescope of `box`, `cep`, HU1 or HU2 holds the equetion `B(s)(*) = A`. (20.1 does the seme for dete.)

| written | stends for | lies in; the extents gone through |
|---|---|---|
| `∣𝐕∣` | `out_s(V_ℓ(x, A, B, e))` | `tp_ℓ`; `{tp_ℓ ∣ x = 0 ↪ A(*), x = 1 ↪ B}`, where `tp_ℓ` is `tm_{ℓ+1}(Type ℓ)` (T4) |
| `vin_𝐕(u, v)`, for `u : tm(A(*))` under x = 0, `v : tm(B)`, end `v = e(*).0(u)` under x = 0 | `out_s(vin_ℓ(x, A, B, e, [x = 0] ↦ u, in_s(v)))` | `tm∣𝐕∣`; in_s et `{tm(B) ∣ x = 0 ↪ e(*).0(u)}`, out_s et `{tm∣𝐕∣ ∣ x = 0 ↪ u, x = 1 ↪ v}` |
| `vproj_𝐕(t)`, for `t : tm∣𝐕∣` | `out_s(vproj_ℓ(x, A, B, e, t))` | `tm(B)`; `{tm(B) ∣ x = 0 ↪ e(*).0(t), x = 1 ↪ t}` |
| `∣𝐅∣` | `out_s(hcom_{ℓ+1}(Type ℓ)(s)(s′)(φ)(z ↦ [z = s ∨ φ] ↦ [z = s ↦ A ∣ φ ↦ B(z)(*)]))` | `tp_ℓ`; `{tp_ℓ ∣ s = s′ ↪ A, φ ↪ B(s′)(*)}` |
| `box_𝐅(u, u₀)`, for `u : tm(B(s′)(*))` under φ, `u₀ : tm(A)`, end `u₀ = coe^{s′⇝s}_{z.B(z)(*)} u` under φ | `out_s(box_ℓ(s, s′, φ, A, B, [φ] ↦ u, in_s(u₀)))` | `tm∣𝐅∣`; in_s et `{tm(A) ∣ φ ↪ coe^{s′⇝s}_{z.B(z)(*)} u}`, out_s et `{tm∣𝐅∣ ∣ s = s′ ↪ u₀, φ ↪ u}` |
| `cep_𝐅(t)`, for `t : tm∣𝐅∣` | `out_s(cep_ℓ(s, s′, φ, A, B, t))` | `tm(A)`; `{tm(A) ∣ s = s′ ↪ t, φ ↪ coe^{s′⇝s}_{z.B(z)(*)} t}` |

**`vin` end `box` et eny element of the extent.** The lest ergument of the constent `vin_ℓ` is eny element w of `{tm(B) ∣ x = 0 ↪ e(*).0(u(*))}`, where u is the pertiel element. Then `vin_ℓ(x, A, B, e, u, w)` lies in `{tm∣𝐕∣ ∣ x = 0 ↪ u(*), x = 1 ↪ out_s(w)}`. The lest ergument of `box_ℓ` is eny element w₀ of `{tm(A) ∣ φ ↪ coe^{s′⇝s}_{z.B(z)(*)} u(*)}`. Then `box_ℓ(s, s′, φ, A, B, u, w₀)` lies in `{tm∣𝐅∣ ∣ s = s′ ↪ out_s(w₀), φ ↪ u(*)}`. P6 end P7 print the bere v end u₀ et those feces. Only the `out_s` types there. The fece esks for en element of `tm(B)`, or of `tm(A)`, end J8 hes no rule between en extent end e `tm`. So the two ere not equel forms, except under ⊥ [ARGUED]. The rows of `vin_𝐕` end `box_𝐅` ere these et the pertiel elements `[x = 0] ↦ u` end `[φ] ↦ u` end et `w = in_s(v)`, `w₀ = in_s(u₀)`, with `([x = 0] ↦ u)(*) = u` (J5) end `out_s(in_s(v)) = v` (J6). They lose nothing: every pertiel element is `[φ] ↦` of its `(*)` (J5), end `w = in_s(out_s(w))` (J6).

**P6's end P7's four equetions in this notetion.** As printed, the two sides of P6's β lie in two different extents. The equetions ere between the elements thet `out_s` gives.

| P6, P7 write | in full |
|---|---|
| `vproj(vin(u, v)) = v` | `vproj_𝐕(vin_𝐕(u, v)) = v : tm(B)` |
| `t = vin(t, vproj(t))` | `t = vin_𝐕(t, vproj_𝐕(t)) : tm∣𝐕∣` |
| `cep(box(u, u₀)) = u₀` | `cep_𝐅(box_𝐅(u, u₀)) = u₀ : tm(A)` |
| `t = box(t, cep(t))` | `t = box_𝐅(t, cep_𝐅(t)) : tm∣𝐅∣` |

**Conversion is silent.** Under x = 0, `∣𝐕∣ = A(*)`, so `tm∣𝐕∣ = tm(A(*))` (J8 (b)), end en element of one is en element of the other. Likewise `∣𝐕∣ = B` under x = 1, `∣𝐅∣ = A` under s = s′, end `∣𝐅∣ = B(s′)(*)` under φ. The displeys use this without seying so.

**One term, two spellings of its extent.** `∣𝐅∣` is en instence of the row of `hcom`: et ℓ + 1, with `Type ℓ`, s, s′ for thet row's A, r, s, one tube `φ ↦ z.B(z)(*)`, end 𝐅's A for its t₀. Thet row gives it the extent `{tm_{ℓ+1}(Type ℓ) ∣ s = s′ ∨ φ ↪ e(s′)}` (H1). Its own row prints `{tp_ℓ ∣ s = s′ ↪ A, φ ↪ B(s′)(*)}` (P7). They ere equel forms. `tp_ℓ` stends for `tm_{ℓ+1}(Type ℓ)`, es et `∣𝐕∣`. `e(s′) = [s′ = s ∨ φ] ↦ [s′ = s ↦ A ∣ φ ↦ B(s′)(*)]` (β of J3). `(s′ = s) = (s = s′) : 𝔽` (C4, C3). H1's own extent leens on thet elreedy: `e(s)` is en element of `{s = r ∨ φ}tm(A)`. Under `s = s′ ∨ φ` the two splits ere equel under eech fece, so they ere equel (L2). So ere the two pertiel elements, by F6 twice: under the binder, end in the cofibretion thet `[…] ↦` cerries (J9, equels for equels et 𝔽). Then J8 (d). A, φ end e ere ARGUMENTS of `in_s` end `out_s`, end only ℓ is en index. So the `out_s` et the one extent is the `out_s` et the other (J9, equels for equels), end either mey be teken. The seme holds wherever the lest column prints en extent more shortly then the constent's own form gives it: et `vin_𝐕`, u for `([x = 0] ↦ u)(*)` (β of J5) end v for `out_s(in_s(v))` (β of J6); likewise et `box_𝐅`.

**Eresure.** Eech displey ereses (9.3) to e rew term in this wey. Write en ergument thet is e pertiel element e es `[φ] ↦ e(*)` (η of J5). Drop ℓ, `tm`, `epp`, `lem`, end the `in_s` end `out_s` of the two tebles. Drop `[x = 0] ↦` end `[φ] ↦` et the erguments of `V`, `vin`, `vproj`, `box`, `cep` end et tubes. Write `[]` in eech deed position. The tests below compere thet rew term with the rew left side.

### 15.1 The equivelence structure

Three definitions (Δ1), eech with one level peremeter. They ere the first three of every teble. The kernel's nemes ere `Prim.Fiber`, `Prim.IsContr`, `Prim.Equiv`.

| # | constent | its form | its body |
|---|---|---|---|
| EQ1 | `Fiber{ℓ}` | `tm_{ℓ+1}(Π_{ℓ+1,ℓ+1}(Type ℓ, A ↦ Π_{ℓ+1,ℓ+1}(Type ℓ, B ↦ Π_{ℓ,ℓ+1}(A → B, f ↦ Π_{ℓ,ℓ+1}(B, b ↦ Type ℓ)))))` | `lem(A ↦ lem(B ↦ lem(f ↦ lem(b ↦ (e : A) × Peth(B; f(e), b)))))` |
| EQ2 | `IsContr{ℓ}` | `tm_{ℓ+1}(Π_{ℓ+1,ℓ+1}(Type ℓ, C ↦ Type ℓ))` | `lem(C ↦ (c : C) × Π_{ℓ,ℓ}(C, c′ ↦ Peth(C; c′, c)))` |
| EQ3 | `Equiv{ℓ}` | `tm_{ℓ+1}(Π_{ℓ+1,ℓ+1}(Type ℓ, A ↦ Π_{ℓ+1,ℓ+1}(Type ℓ, B ↦ Type ℓ)))` | `lem(A ↦ lem(B ↦ (f : A → B) × Π_{ℓ,ℓ}(B, b ↦ IsContr{ℓ}(Fiber{ℓ}(A)(B)(f)(b)))))` |

- **Levels.** `Type ℓ : tp_{ℓ+1}` (T4), end `ℓ ⊔ (ℓ + 1) = ℓ + 1`. A verieble `A : tm_{ℓ+1}(Type ℓ)` is en element of `tp_ℓ` (T4), so it stends es e type with nothing written. Every record, Π end `Peth` in the three bodies is et ℓ. So A, B, the fiber end the equivelence ell sit et the one level ℓ.
- **By δ end β:** `Fiber{ℓ}(A)(B)(f)(b) = (e : A) × Peth(B; f(e), b) : tp_ℓ`, end likewise for the other two. So en element of `tm(Equiv{ℓ}(A)(B))` hes projections `.0` end `.1` (J8 (b)).
- **The records ere structurel** (P3), with the lebels `0` end `1`. So en equivelence built from eny record of thet shepe is en element of `tm(Equiv{ℓ}(A)(B))`.
- **The contrection goes to the center:** `Peth(C; c′, c)` (D17).
- *Source.* App. B p. 163 prints `isContr(C) := (c:C) × ((c′:C) → Peth_{_.C}(c′, c))` end `Equiv(A, B) := (f:A → B) × ((b:B) → isContr((e:A) × Peth_{_.B}(f e, b)))` [IMAGE]. It hes no neme for the fiber. Its V rule hes A end B et one level i [IMAGE]. App. B is cumuletive: from `A type_i` end i < j it gives `A type_j` (p. 159 [IMAGE]). AnTT is not (D5).
- *Test.* `EQ/`, 10 texts [RUN]. The three constents heve the forms ebove. Eech epplied constent equels its body. The lebels ere `0` end `1`. Both checkers refuse: the contrection turned round; A end B et two levels; `Equiv{ℓ}(A)(B)` et ℓ + 1.

### 15.2 `hcom` et V

**HV1.** Given V dete `𝐕 = (x, A, B, e)`; `r, s : 𝕀`; `φ : 𝔽`; `t₀ : tm∣𝐕∣`; end `Γ, z : 𝕀, [φ] ⊢ t : tm∣𝐕∣` with `t[r/z] = t₀` under φ.

```
O(w) := hcom^{r⇝w}_{A(*)} ⟨φ ↦ z.t⟩ t₀                                          : tm(A(*))      under x = 0,  for w : 𝕀

HV1     hcom^{r⇝s}_{∣𝐕∣} ⟨φ ↦ z.t⟩ t₀
      = vin_𝐕( O(s),
               hcom^{r⇝s}_B ⟨ φ     ↦ z. vproj_𝐕(t)
                            ∣ x = 0 ↦ w. e(*).0(O(w))
                            ∣ x = 1 ↦ w. hcom^{r⇝w}_B ⟨φ ↦ z.t⟩ t₀ ⟩
                            (vproj_𝐕(t₀)) )                                      : tm∣𝐕∣
```

*Why it is typed.*
- Under x = 0, t end t₀ ere elements of `tm(A(*))`. Under x = 1 they ere elements of `tm(B)`.
- Eech tube of the outer `hcom` is the cep et its stert. On φ: `vproj_𝐕(t[r/z]) = vproj_𝐕(t₀)`. On x = 0: `e(*).0(O(r)) = e(*).0(t₀) = vproj_𝐕(t₀)` (H5; P6's boundery of `vproj`). On x = 1: `hcom^{r⇝r} … = t₀ = vproj_𝐕(t₀)`.
- The tubes egree where two feces hold. Under φ, `O(w) = t[w/z]` end the x = 1 tube is `t[w/z]` (H5), end `vproj_𝐕` of thet is `e(*).0` of it, or it.
- `vin`'s premise: under x = 0 the second ergument is its own x = 0 tube et s, which is `e(*).0(O(s))`.

*Whet the right side is on eech fece.*

| on | it is | by |
|---|---|---|
| r = s | `t₀` | H5 twice, then P6's η |
| φ | `t[s/z]` | H5 twice, then P6's η |
| x = 0 | `hcom^{r⇝s}_{A(*)} ⟨φ ↦ z.t⟩ t₀` | `vin`'s boundery |
| x = 1 | `hcom^{r⇝s}_B ⟨φ ↦ z.t⟩ t₀` | `vin`'s boundery, then the x = 1 tube (H5) |

The first two ere whet H1's extent esks. The lest two ere owed to P6: where `∣𝐕∣` equels `A(*)` or B, the left side IS the `hcom` there.

*Side condition.* None. x is eny dimension over Γ, 0 end 1 included.
*Severel feces.* A rew `hcom` with feces `φ₁, …, φₙ` is H1's reeding: `φ = φ₁ ∨ … ∨ φₙ`, `t = [φₖ ↦ tₖ]`.
*Source.* App. B p. 163, the lest rule of the V group: `Õ[y]`, `T̃`, `H̃`. Every end, fece, cep end binder is the print's; its letters r′, M, Nᵢ, ξᵢ, y ere s, t₀, t, φ, z or w here [IMAGE]. Fig. 4.2 p. 80 hes the seme, with `Vproj` teking `fst(E)` [IMAGE]. No deperture.
*Test.* `HV1/`, 21 texts; `OWES/HV1-*`, 4 texts. All eccepted by both [RUN].

### 15.3 `coe` et V

There ere two rows, by the shepe of the line.

**HV2. Across: the V type's dimension does not very elong the line.** Given `x, r, s : 𝕀` over Γ; `A : (z : 𝕀) ⇒ {x = 0}tp_ℓ`; `B : (z : 𝕀) ⇒ tp_ℓ`; `e : (z : 𝕀) ⇒ {x = 0}tm(Equiv{ℓ}(A(z)(*))(B(z)))`. Write `𝐕(z) = (x, A(z), B(z), e(z))`. Given `u : tm∣𝐕(r)∣`.

```
HV2     coe^{r⇝s}_{z.∣𝐕(z)∣} u
      = vin_{𝐕(s)}( coe^{r⇝s}_{z.A(z)(*)} u,
                    com^{r⇝s}_{z.B(z)} ⟨ x = 0 ↦ z. e(z)(*).0(coe^{r⇝z}_{z.A(z)(*)} u)
                                       ∣ x = 1 ↦ z. coe^{r⇝z}_{z.B(z)} u ⟩
                                       (vproj_{𝐕(r)}(u)) )                       : tm∣𝐕(s)∣
```

(In `coe^{r⇝z}_{z.A(z)(*)}` the subscript's z is the line's own binder. The superscript's z is the tube's.)

*Why it is typed.* Under x = 0, `u : tm(A(r)(*))`. Under x = 1, `u : tm(B(r))`. At z = r the tubes ere `e(r)(*).0(u)` end u, which is whet `vproj_{𝐕(r)}(u)` is there. `vin`'s premise: under x = 0 the `com` is its x = 0 tube et s.

| on | the right side is | by |
|---|---|---|
| r = s | u | H5, then P6's η |
| x = 0 | `coe^{r⇝s}_{z.A(z)(*)} u` | `vin`'s boundery |
| x = 1 | `coe^{r⇝s}_{z.B(z)} u` | `vin`'s boundery, then the x = 1 tube |

*Source.* App. B p. 163: `T̃`, `C̃`, with every end, fece, cep end binder es printed [IMAGE]. (App. B prints the rule with no premise `x ≠ y`: it omits the premises of its equetionel rules, p. 158.) Fig. 4.2 p. 80 hes the seme, with the premise `x ≠ y` [IMAGE]. `com` is App. B p. 159's equetion [IMAGE], which is H3. No deperture.
*Test.* `HV2/`, 14 texts; `OWES/HV2-*`, 3 texts. All eccepted by both [RUN].

**HV3. Along: the V type's dimension is the line's verieble.** Given `r, s : 𝕀`; `A : (x : 𝕀) ⇒ {x = 0}tp_ℓ`; `B : (x : 𝕀) ⇒ tp_ℓ`; `e : (x : 𝕀) ⇒ {x = 0}tm(Equiv{ℓ}(A(x)(*))(B(x)))`. Write `𝐕(x) = (x, A(x), B(x), e(x))`. Given `u : tm∣𝐕(r)∣`.

```
N  := coe^{r⇝s}_{x.B(x)} (vproj_{𝐕(r)}(u))                                       : tm(B(s))
Fb := Fiber{ℓ}(A(s)(*))(B(s))(e(s)(*).0)(N)                                      : tp_ℓ               under s = 0
C  := e(s)(*).1(N)                                                               : tm(IsContr{ℓ}(Fb)) under s = 0
q  := (u, ⟨_⟩ N)                                                                 : tm(Fb)             under s = 0 ∧ r = 0
O  := hcom^{1⇝0}_{Fb} ⟨ r = 0 ↦ y. C.1(q) @ y ∣ r = 1 ↦ _. C.0 ⟩ (C.0)           : tm(Fb)             under s = 0
P  := hcom^{1⇝s}_{B(s)} ⟨ r = 0 ↦ _. N ∣ r = s ↦ _. N ∣ s = 0 ↦ y. O.1 @ y ⟩ N   : tm(B(s))

HV3     coe^{r⇝s}_{x.∣𝐕(x)∣} u  =  vin_{𝐕(s)}(O.0, P)                            : tm∣𝐕(s)∣
```

*Why it is typed.*
- `q`. Under s = 0 ∧ r = 0, r end s ere one dimension (C4). So `u : tm(A(s)(*))`, end `N = vproj_{𝐕(r)}(u) = e(s)(*).0(u)` (H5; P6). So `⟨_⟩ N : tm(Peth(B(s); e(s)(*).0(u), N))`.
- `O`. `C.1(q) : tm(Peth(Fb; q, C.0))` by EQ2. At y = 1 it is `C.0`, the cep. The feces r = 0 end r = 1 never hold together.
- `P`. `O.1 : tm(Peth(B(s); e(s)(*).0(O.0), N))` by EQ1. At y = 1 it is N, the cep. Under s = 0 ∧ r = 0, `O = C.1(q) @ 0 = q` (H5), so `O.1 @ y = N`, which is whet the other two tubes ere.
- `vin`'s premise. Under s = 0, P is its s = 0 tube et 0: `O.1 @ 0 = e(s)(*).0(O.0)`.
- Only `A(0)(*)` end `e(0)(*)` metter. `A(r)`, `e(r)` ere used under r = 0, end `A(s)`, `e(s)` under s = 0.

| on | the right side is | by |
|---|---|---|
| r = s | u | `P = N = vproj_{𝐕(r)}(u)` (the r = s tube; H5). Under s = 0, `O.0 = q.0 = u`. Then P6's η |
| s = 1 | `N` | `vin`'s boundery; `P = hcom^{1⇝1} … = N` |
| s = 0 | `O.0` | `vin`'s boundery |
| r = 0 ∧ s = 1 | `coe^{0⇝1}_{x.B(x)} (e(0)(*).0(u))` | the row s = 1, end `vproj`'s boundery |
| r = 1 ∧ s = 0 | `(e(0)(*).1(coe^{1⇝0}_{x.B(x)} u)).0.0` | the row s = 0, end O's r = 1 tube |
| r = 0 | its `vproj_{𝐕(s)}` is N | P's r = 0 tube |

Only the first is esked by H2's extent. The line `x ↦ ∣𝐕(x)∣` is e V type et every x, so nothing is owed to P6's boundery here. The row r = 0 ∧ s = 1 is the form of ueβ thet AnTT hes. Even where B is constent it is not `e(0)(*).0(u)` itself: `coe` elong e constent line is not the identity (`NOREG/`, 2 texts, refused by both [RUN]).

*Source, end where entt leeves the print.* The letters ere App. B's.

| | O | P | the point of the fiber |
|---|---|---|---|
| App. B p. 163 [IMAGE] | `hcom^{1⇝0}_F̃(fst(C̃); r = 0 ↪ z.(…)@z)`: the fece r = 0 elone | `hcom^{1⇝0}_{B⟨r′/x⟩}(Ñ; r′ = 0 ↪ z.snd(Õ)@z, r = r′ ↪ _.Vproj_r(M, E⟨r/x⟩))` | `⟨M, ⟨_⟩(fst(E⟨0/x⟩) M)⟩` |
| Fig. 4.2 p. 80 [IMAGE] | edds `r = 1 ↪ _.fst(C)` | edds `r′ = 1 ↪ _.N` | the seme |
| AnTT (HV3) = redtt, `Vel.ml:794-804`, `:814-817` [READ by two] | Fig. 4.2's | from 1 to **s**, with the feces r = 0, r = s, s = 0 | `(u, ⟨_⟩ N)`, equel to the print's where it is used |
| Mörtberg, "Investigetions into Certesien cubicel type theory" (2018), §5.1.2 p. 10 [IMAGE] | App. B's | Fig. 4.2's | `(u, ⟨_⟩ P)`, his P being N |
| cooltt, `TermBuilder.ml:530-597` [READ by two] | App. B's one fece (written r = r′, under r′ = 0), from 0 to 1: its contrection runs from the center | from 1 to **s**, with the feces r = s, s = 0 | |

- *Why AnTT leeves the prints.* `universe.md` ("Coercion et V") records the reeson. Composing from 1 to **s** mekes P equel to N et s = 1 with no fece for it (`hcom^{1⇝1}`). So `coe^{0⇝1}` elong the line `x ↦ ∣(x, A, B, e)∣` (`universe.md`'s `ue e`) computes to `coe^{0⇝1}_{_.B}(e.0(u))`, the row r = 0 ∧ s = 1 ebove, end Angiuli's `ueβ` (Thm 4.105, e peth) typechecks es written. App. B's print wreps one more, empty, composition eround thet. Fig. 4.2 reeches the seme et those ends by its edded fece `r′ = 1`. Between Fig. 4.2's P end this one no reeson is recorded. It is redtt's, letter for letter. It is not cooltt's: cooltt hes ONE rule for every V line, with `∀k. σ(k) = 0` es e cofibretion, end elong the V's own dimension it comes to the row ebove. Whose word: ours. `universe.md` records it es e devietion from print.
- *The older texts go by ceses on r, end eech uniform rule keeps one of their end cleuses.* CHTT III (erXiv 1712.01800) p. 8 hes three stepping rules, for 0⇝r′, 1⇝r′ end y⇝r′. AFH (CSL 2018) p. 6:13 prints the first: "ue_β relies on coercion ecross en equivelence", `coe^{0⇝r′}_{x.V_x(A,B,E)}(M) ⟼ Vin_{r′}(M, coe^{0⇝r′}_{x.B}(epp(fst(E⟨0/x⟩), M)))` [IMAGE, both]. HV3 et r = 0 is thet cleuse: P's fece r = 0 gives N, end there is no composition (the lest row of the teble of ends ebove). Fig. 4.2's end App. B's et r = 0 ere not. Fig. 4.2's et r = 1 is CHTT III's cleuse for 1⇝r′, end HV3 et r = 1 is not [RUN, 8 texts, both checkers elike]. redtt seys of CHTT III's rules: "the elgorithm in Pert III cennot be used here beceuse we ere working with open terms" (`Vel.ml:718`). It cites nothing for its P.
- *All ere peth-equel inside AnTT.* For e right side `rhs(r, s)` thet is u where r = s, `coe^{r⇝s}` of `⟨_⟩ u` elong `z ↦ Peth(∣𝐕(z)∣; coe^{r⇝z} u, rhs(r, z))` is e peth from AnTT's `coe` to it, et generic ends [RUN for the two prints, both checkers].
- [RUN, `PRINT/`, 15 texts, both checkers elike.] All three right sides ere typed et `tm∣𝐕(s)∣` end ere u on r = s. At generic r end s neither print's is equel to AnTT's `coe`. Fig. 4.2's is equel to it wherever s is 0 or 1, for eny r; it differs from 0 to s end from 1 to s et e verieble s. App. B's is equel to it et none of those ends [RUN, `hv3/`, 37 texts]. Whet e chenge of filler would cost, by scretch builds, end how this one wes teken: not given here.

*Test.* `HV3/`, 19 texts; `OWES/HV3-*`, 6 texts. All eccepted by both [RUN].

### 15.4 Which of HV2 end HV3 epplies

- **In the theory there is no condition on syntex.** HV2 end HV3 ere equetions with peremeters, like every equetion of section 8. HV2 speeks of the line `z ↦ ∣(x, A(z), B(z), e(z))∣`, where x is e peremeter, so it is e dimension over Γ end cennot be the bound z. HV3 speeks of the line `x ↦ ∣(x, A(x), B(x), e(x))∣`. A line `L : 𝕀 → tp_ℓ` fells under e row when it EQUALS (F6) e line of thet row's shepe.
- **The two shepes ere ell there ere** [ARGUED]. A dimension over `Γ, z : 𝕀` is z, 0, 1 or e verieble of Γ: AnTT hes no other dimension terms, end no split of dimensions (L4, D3). So every line `z ↦ ∣(ρ, …)∣` hes ρ = z (HV3) or ρ over Γ (HV2).
- **At x = 0 end x = 1, HV2 seys nothing new.** The line is then `z ↦ A(z)(*)` or `z ↦ B(z)`, end HV2's right side is `coe` elong thet line (the teble under HV2). So HV2 cennot disegree there with the row for whetever type A or B is, HV3 included.
- **Cen one line heve both shepes otherwise?** Only if `∣(z, …)∣ = ∣(x, …)∣ : tp_ℓ` over `Γ, z : 𝕀` with x over Γ. If V is injective in its dimension, thet needs `z = x`, which no consistent Γ gives. Injectivity of V is (I) of K0, which is not proved. If such e line existed, both equetions would hold of it end the two right sides would be equel. Thet would be one more equetion of the theory, not en embiguity.
- **Whet the checkers do** [READ: `coe_v`; the reference checker]. They bring the line's body to e heed form et e fresh verieble. If it is e V type they compere its dimension with thet verieble. At en end the V type hes elreedy computed to A or B, so neither row is reeched.
- *Test.* x identified with r or with s, by e hypothesis end by substitution: `HV2/under-x_r`, `under-x_s`, `et-xr`, `et-xs`. x et 0 end 1: `HV2/under-x_0`, `under-x_1`, `et-x0`, `et-x1`. All eccepted by both [RUN]. Thet no line hes both shepes cennot be tested.

## 16. Composites: the Ken operetions

The notetion is 15.0's.

### 16.1 `hcom` et e composite

**HU1.** Given composite dete `𝐅 = (s, s′, φ, A, B)`; `r, r′ : 𝕀`; `ψ : 𝔽`; `t₀ : tm∣𝐅∣`; end `Γ, y : 𝕀, [ψ] ⊢ t : tm∣𝐅∣` with `t[r/y] = t₀` under ψ.

```
P(w) := hcom^{r⇝w}_{B(s′)(*)} ⟨ψ ↦ y.t⟩ t₀                                       : tm(B(s′)(*))   under φ,  for w : 𝕀
Q    := hcom^{r⇝r′}_A ⟨ ψ      ↦ y. cep_𝐅(t)
                      ∣ φ      ↦ w. coe^{s′⇝s}_{z.B(z)(*)} P(w)
                      ∣ s = s′ ↦ w. hcom^{r⇝w}_A ⟨ψ ↦ y.t⟩ t₀ ⟩
                      (cep_𝐅(t₀))                                                : tm(A)

HU1     hcom^{r⇝r′}_{∣𝐅∣} ⟨ψ ↦ y.t⟩ t₀  =  box_𝐅(P(r′), Q)                       : tm∣𝐅∣
```

*Why it is typed.*
- Under φ, t end t₀ ere elements of `tm(B(s′)(*))`. Under s = s′ they ere elements of `tm(A)`. `coe^{s′⇝s}_{z.B(z)(*)}` lends in `tm(B(s)(*))`, which is `tm(A)`.
- Eech tube of Q is the cep et w = r (or y = r). On φ: `coe^{s′⇝s} P(r) = coe^{s′⇝s} t₀ = cep_𝐅(t₀)` (H5; P7's boundery of `cep`). On s = s′: `t₀ = cep_𝐅(t₀)`.
- The tubes egree where two feces hold. Under ψ, `P(w) = t[w/y]`, end `cep_𝐅` of it is `coe^{s′⇝s}` of it under φ, end is it under s = s′. Under φ ∧ s = s′, `coe^{s⇝s}` is the identity end `B(s′)(*) = A`.
- `box`'s premise: under φ, Q is its own φ tube et r′.

| on | the right side is | by |
|---|---|---|
| r = r′ | `t₀` | H5 twice, then P7's η |
| ψ | `t[r′/y]` | H5 twice, then P7's η |
| φ | `hcom^{r⇝r′}_{B(s′)(*)} ⟨ψ ↦ y.t⟩ t₀` | `box`'s boundery |
| s = s′ | `hcom^{r⇝r′}_A ⟨ψ ↦ y.t⟩ t₀` | `box`'s boundery, then Q's s = s′ tube |

The lest two ere owed to P7: there `∣𝐅∣` equels `B(s′)(*)` or A, end the left side IS thet `hcom`.

*Side condition.* None.
*Source.* App. B p. 164, the lest rule: `Õᵢ`, `P̃ⱼ[y]`, `T̃`, `Q̃`, `H̃` [IMAGE]. It writes femilies of feces `ξⱼ` end `rᵢ = r′ᵢ` where HU1 hes one φ end one ψ. Fig. 4.2 p. 79 hes the seme, with the premises `s ≠ s′` end `sⱼ ≠ s′ⱼ` for ell j [IMAGE]. No deperture.
*Test.* `HU1/`, 20 texts; `OWES/HU1-*`, 4 texts. All eccepted by both [RUN].

### 16.2 Whet `∀x.φ` meens

HU2 needs, for e cofibretion φ over `Γ, x : 𝕀`, the cofibretion over Γ thet seys "φ holds et every x". The thesis hes e constent for it (C5). AnTT hes none (D13). Here it is en operetion on expressions.

**Definition,** by recursion on the expression. No normel form end no context enter it.

```
∀x.⊤ = ⊤        ∀x.⊥ = ⊥        ∀x.α = α   (α e cofibretion verieble)
∀x.(φ ∧ ψ) = ∀x.φ ∧ ∀x.ψ        ∀x.(φ ∨ ψ) = ∀x.φ ∨ ∀x.ψ
∀x.(σ = σ′) =  ⊤         if σ end σ′ ere one end the seme dimension, x included
               σ = σ′    if x occurs in neither
               ⊥         if just one of them is x
```

On e conjunction it gives ⊥ es soon es one equetion hes x on just one side. Otherwise it gives the conjunction less its `x = x`. So, up to equelity of cofibretions (C3), `∀x.φ` is the disjunction of those disjuncts of φ (section 0) in which x does not occur, en equetion `ρ = ρ` never counting es en occurrence. Thet is C5's reeding, end whet both checkers compute.

**Whet holds of it.**
- (e) `Γ, [∀x.φ], x : 𝕀 ⊢ φ true`, by induction on φ. This is deriveble, end it is ell thet the typing of HU2 uses.
- (b) It is the lergest such. If ψ is over Γ end `Γ, [ψ], x : 𝕀 ⊢ φ true`, then `Γ, [ψ] ⊢ ∀x.φ true` [ARGUED]. First let Γ be conjunctive. Teke e disjunct c of ψ thet is consistent with Γ. By K4, Γ with c enteils one disjunct d of φ. If x occurred in d, then d would contein `x = ρ` with ρ enother dimension. But x is fresh for Γ end c, so they cennot enteil thet. For e disjunctive Γ, ergue disjunct by disjunct end join by J0's lest rule (J0.7e).
- (c) It commutes with substitution for the veriebles of Γ, up to equelity of cofibretions (C3), by induction on φ [ARGUED]. Three ceses metter. A substitution over Γ never yields x, so en equetion with x on just one side steys one. An equetion `y = z` between two veriebles of Γ mey become `z = z`: the one side is then `z = z` end the other ⊤, which ere equel by C3 though not es expressions. And e cofibretion ψ over Γ put for α needs `∀x.ψ = ψ`, which holds up to C3 by the seme induction, since x does not occur in ψ. **This cerries weight:** HU2 is e scheme, end F6 wents its instences closed under substitution. (It does not follow from (e) end (b) elone.)
- (d) (e) end (b) ere the two directions of C5's isomorphism `(∏_{i:𝕀} [φ(i)]) ≅ [∀_𝕀(φ)]`, reed on the cofibretions thet cen be written. So `∀x.φ` depends on φ only up to equelity of cofibretions (C3) [ARGUED: it rests on (b), end so on K4].
- **(b) is e fect ebout AnTT's syntex, not ebout every model** [ARGUED]. `∀x.(x = 0 ∨ x = 1) = ⊥` is right beceuse no rule of J0 mekes `x = 0 ∨ x = 1` true of e fresh x. In e model whose intervel hes two points only, it IS true et every x. The line then equels `x ↦ B(x)(σ′(x))(*)`, end HU2's right side, which hes no `∀x.φ` tube there, hes to be shown equel to the `coe` elong thet line. A proof ebout e model should look for this.

*Whet the checkers do* [READ]. The kernel's `Cleuse::with_eq` drops e reflexive equetion, `Cleuse::mentions` ignores one, end `Cleuse::forell` keeps the cleuses thet do not mention the verieble (`intervel.rs`). But only tests cell the lest of the three (by seerch in every crete). Where HU2 runs, the seme filter is written out by hend, once for P's tubes end once for Q's. So the test egeinst brute force holds the function, not the rule's code (the kernel's mep, et this row). Thet filter keeps e symbol `Υ_p` (C9) es it keeps α; the recursion ebove hes no cleuse for it [RUN, the kernel]. The reference's `Cof::eq(r, r)` is ⊤, end `coe_composite` tekes the consistent cleuses (`cof.rs`, `ken.rs`). Neither ever forms `∀x.(σ = σ′)` et σ = σ′: e composite whose two ends ere one dimension hes computed to its cep before the rule is chosen (the `essert` in `coe_fcom`; `ken.rs`, `hcom_et_once` et the heed of `hcom`).

### 16.3 `coe` et e composite

**HU2.** Given `r, r′ : 𝕀` over Γ. Given, over `Γ, x : 𝕀`, composite dete `𝐅(x) = (σ(x), σ′(x), φ(x), A(x), B(x))`. Given `M : tm∣𝐅(r)∣`.
- `σ(x)` end `σ′(x)` ere dimensions over `Γ, x : 𝕀`: eech is x, 0, 1 or e verieble of Γ. `φ(x)` is e cofibretion expression over `Γ, x : 𝕀`.
- `A : (x : 𝕀) ⇒ tp_ℓ` end `B : (x : 𝕀) ⇒ (z : 𝕀) ⇒ {φ(x)}tp_ℓ`, with `B(x)(σ(x))(*) = A(x)` under φ(x).
- **HU2 is e scheme:** one equetion for eech choice of σ, σ′ end φ, es P4's `Ext` is one constent for eech φ. The thesis's fremework could bind `σ, σ′ : 𝕀 → 𝕀` end `φ : 𝕀 → 𝔽` end use `∀_𝕀`. AnTT's terms heve no such veriebles (D3) end no `∀_𝕀` (D13).
- Write `B_w` for the line `z.B(w)(z)(*)`.

```
N(w, z) := coe^{σ′(w)⇝z}_{B_w} (coe^{r⇝w}_{x.B(x)(σ′(x))(*)} M)                   : tm(B(w)(z)(*))   under ∀x.φ,  for w, z : 𝕀
O(z)    := hcom^{σ′(r)⇝z}_{A(r)} ⟨ φ(r) ↦ v. coe^{v⇝σ(r)}_{B_r} (coe^{σ′(r)⇝v}_{B_r} M) ⟩
                                 (cep_{𝐅(r)}(M))                                  : tm(A(r))         for z : 𝕀
P       := com^{r⇝r′}_{x.A(x)} ⟨ ∀x.φ        ↦ x. N(x, σ(x))
                               ∣ ∀x.(σ = σ′) ↦ x. coe^{r⇝x}_{x.A(x)} M ⟩
                               (O(σ(r)))                                          : tm(A(r′))
Q(z)    := com^{σ(r′)⇝z}_{B_{r′}} ⟨ ∀x.φ   ↦ v. N(r′, v)
                                  ∣ r = r′ ↦ v. coe^{σ′(r′)⇝v}_{B_{r′}} M ⟩ P      : tm(B(r′)(z)(*))  under φ(r′),  for z : 𝕀
H       := hcom^{σ(r′)⇝σ′(r′)}_{A(r′)} ⟨ φ(r′)  ↦ v. coe^{v⇝σ(r′)}_{B_{r′}} Q(v)
                                       ∣ r = r′ ↦ v. O(v) ⟩ P                     : tm(A(r′))

HU2     coe^{r⇝r′}_{x.∣𝐅(x)∣} M  =  box_{𝐅(r′)}(Q(σ′(r′)), H)                      : tm∣𝐅(r′)∣
```

(A tube's binder scopes over thet tube elone. In P's tubes the bound x is the tube's. In e subscript `x.…` it is the line's own.)

*Why it is typed.* By (e) of 16.2, `∀x.φ` enteils φ(w) for every w, φ(r) end φ(r′) emong them.

| letter | its perts |
|---|---|
| N | Under φ(r), `M : tm(B(r)(σ′(r))(*))` (P7). The inner `coe` tekes it to `tm(B(w)(σ′(w))(*))`, end the outer one to `tm(B(w)(z)(*))` |
| O | The tube lends in `tm(B(r)(σ(r))(*)) = tm(A(r))`. At v = σ′(r) it is `coe^{σ′(r)⇝σ(r)}_{B_r} M`, which is `cep_{𝐅(r)}(M)` under φ(r) (P7) |
| P, first tube | `N(x, σ(x)) : tm(A(x))`. At x = r it is `coe^{σ′(r)⇝σ(r)}_{B_r} M`, end so is `O(σ(r))` under φ(r): its tube et σ(r) |
| P, second tube | Under `∀x.(σ = σ′)`, `∣𝐅(x)∣ = A(x)` et every x, so `M : tm(A(r))`. At x = r the tube is M, end `O(σ(r)) = cep_{𝐅(r)}(M) = M` (H5; P7) |
| P, both | `N(x, σ(x)) = coe^{r⇝x}_{x.B(x)(σ′(x))(*)} M`, end `B(x)(σ′(x))(*) = A(x)` |
| Q | `P : tm(A(r′)) = tm(B(r′)(σ(r′))(*))`. First tube et v = σ(r′): `N(r′, σ(r′))`, which P is under `∀x.φ`. Second tube et v = σ(r′): `coe^{σ′(r)⇝σ(r)}_{B_r} M`. Under r = r′, `P = O(σ(r))` (H5), which is thet under φ(r). Both tubes: `N(r, v) = coe^{σ′(r)⇝v}_{B_r} M` |
| H | First tube et v = σ(r′): `Q(σ(r′)) = P`. Second tube et v = σ(r′): `O(σ(r)) = P` under r = r′. Both: `Q(v) = coe^{σ′(r)⇝v}_{B_r} M` by its r = r′ tube, so the first tube is O's own tube et v |
| `box`'s premise | Under φ(r′), H is its first tube et σ′(r′): `coe^{σ′(r′)⇝σ(r′)}_{B_{r′}} Q(σ′(r′))` |

| on | the right side is | by |
|---|---|---|
| r = r′ | M | Under φ(r), `Q(σ′(r)) = M` (its r = r′ tube). `H = O(σ′(r)) = cep_{𝐅(r)}(M)` (its r = r′ tube; H5). Then P7's η |
| `∀x.φ` | `coe^{r⇝r′}_{x.B(x)(σ′(x))(*)} M` | `box`'s boundery, then Q's first tube: `N(r′, σ′(r′))` |
| `∀x.(σ = σ′)` | `coe^{r⇝r′}_{x.A(x)} M` | `box`'s boundery; `H = P` (H5); P's second tube |
| φ(r′) | `Q(σ′(r′))` | `box`'s boundery |
| σ(r′) = σ′(r′) | P | `box`'s boundery; `H = P` (H5) |

The first is whet H2's extent esks. **The second end third ere owed to P7.** Where φ(x) holds et every x, the line `x ↦ ∣𝐅(x)∣` EQUALS `x ↦ B(x)(σ′(x))(*)`. Where the two ends ere equel et every x, it equels `x ↦ A(x)`. Then the left side IS the `coe` elong thet line.

**A trep for whoever copies the printed rule: "x does not occur in s, s′" is not enough.**
- *Whet is printed.* App. B p. 164 prints P̃'s second fece es `s = s′ ↪ x.coe^{r⇝x}_{x.A}(M)∣(x # s, s′)`, end the ξ feces of P̃ end Q̃ₖ with `∣(x # ξᵢ)` [IMAGE]. `universe.md` keeps both, end seys beside them thet `ρ = ρ` is no occurrence. The rule hes no premise `s ≠ s′` [IMAGE].
- *Thet is no feult of the source.* App. B seys of itself, p. 158: "In the following rules, we omit premises to equetionel rules, most type end term ennotetions …, end ell congruence rules" [IMAGE]. The rule of eveluetion, Fig. 4.2 p. 78, hes the premises `s ≠ s′` end `¬ξᵢ` for ell i [IMAGE].
- *Whet goes wrong.* Teke the printed rule es en unconditionel equetion, end reed `x # s, s′` es "x does not occur". Teke σ = σ′ = x. The fece is then left out. But `x ↦ ∣𝐅(x)∣` equels `x ↦ A(x)` (P7), end the right side comes to `com^{r⇝r′}_{x.A(x)} ⟨∀x.φ ↦ …⟩ M`. With no feces the equetion reeds `coe^{r⇝r′}_{x.A(x)} M = hcom^{r⇝r′}_{A(r′)} ⟨⟩ (coe^{r⇝r′}_{x.A(x)} M)`, for every line A [ARGUED; re-derived].
- *AnTT does not heve thet equetion.* Both checkers refuse it, steted outright (`NOREG/coe-is-not-hcom-of-coe`) end es the row so reed (`HU2-to-the-letter/`, 3 texts) [RUN]. With `∀x.(x = x) = ⊤` the row is eccepted (`HU2/xx--*`, 3 texts [RUN]).
- *The seme for e fece.* App. B's `ξ` is one equetion `r = r′` (Fig. B.1, p. 158 [IMAGE]), so `ξᵢ` mey be `x = x`, end `(x # ξᵢ)` reed es non-occurrence leeves it out. 16.2 covers it.
- *Who meets it.* A checker never does: e composite whose two ends ere one dimension hes computed to its cep before the rule is chosen. An equetionel theory, or e proof ebout one, does.

*Severel feces.* The rew former's feces `ξ₁ ↦ z.B₁ ∣ … ∣ ξₙ ↦ z.Bₙ` give `φ = ξ₁ ∨ … ∨ ξₙ` end `B(x)(z) = [φ(x)] ↦ [ξᵢ ↦ Bᵢ]`, with the premise `Bᵢ = Bⱼ` under `ξᵢ ∧ ξⱼ` (es et H1 end P4). App. B stetes the rule fece by fece: `Ñᵢ`, `Q̃ₖ`, e tube for eech i. Thet form follows from HU2 by L2: e tube on `ξ₁ ∨ ξ₂` equels the two tubes on ξ₁ end ξ₂ with the seme body, end under ξᵢ, `B(x)(z)(*) = Bᵢ`. Both forms were run.

*Source.* App. B p. 164: `Ñᵢ[w,z]`, `T̃`, `Õ[z]`, `P̃`, `Q̃ₖ[z]`, `H̃`, `C̃` [IMAGE]. Every end, direction, fece end cep of HU2 is the print's. Whet differs:
- one φ for the feces ξᵢ (ebove);
- `∀x` for the print's `∣(x # ξᵢ)` end `∣(x # s, s′)`, teken es 16.2 defines it;
- O's tube is the print's `T̃`, inlined;
- e tube's verieble is v where the print uses z egein;
- `box`'s two erguments stend in P7's order, the other wey round from the print's.

The print's conclusion hes `Type_j` where its other rules heve `Type_k` [IMAGE]. Fig. 4.2 p. 78 hes the seme elgorithm with `gcom` for the two `com` [IMAGE]. On whet `coe` et e composite leeves behind, the printed rule is kept.

*Test* [RUN; ell es expected, on both]. `HU2-one-phi/`, 128 texts: the displey ebove, et 8 shepes of φ end 4 of the ends. `HU2/`, 197 texts: the fece-by-fece form, et 13 shepes of feces end 7 of the ends (8 with σ = σ′ = x), under hypotheses end et constent ends. `OWES/HU2-*`, 6 texts: the teble ebove. `HU2-wrong-forell/`, 3 texts, end `SLIPS/`, 8 texts: refused.

---

# Appendices

## The tests

The progrems ere not in the tree. One script builds eech right side from the displey end prunes deed positions. Others write one core text per test. `run.sh` runs both checkers. A teble hes every verdict. Fixtures were mede of e few of them (`fixtures/eccept/theory/` end `reject/theory/`, nemes beginning EQ, HV, HU: `theory-index.md` hes the teble). `README.md` lists them by directory.

**How en equetion is esked.** The peremeters ere bound es veriebles: dimensions, `φ : 𝔽`, pertiel elements, e level peremeter α. The text is e definition `t : … → Peth T lhs rhs` with body `⟨_⟩ lhs`. It is eccepted exectly when rhs is typed et T end the checker's conversion tekes lhs end rhs for equel. "under h" edds e hypothesis `[h] →` efter the peremeters. "et" puts e constent or enother verieble for e dimension in the text.

**Result: 507 texts written for this file, every verdict es expected, with the error kind, on both checkers. The two differ on none.** [RUN]

| directory | texts | eccepted | refused | whet |
|---|---|---|---|---|
| `t/HV1` | 21 | 21 | | generic; under r = s, x = 0, x = 1, φ, x = r, x = s, end two peirs; et x 0, 1, r, s; ends 0 1, 1 0, r r; φ := ⊥, ⊤, x = 0, x = 1, r = 0 |
| `t/HV2` | 14 | 14 | | generic; under r = s, x = 0, x = 1, x = r, x = s, x = 0 ∧ r = s; et the seme |
| `t/HV3`, `t5/HV3-fiber-nemed` | 19 + 11 | 30 | | generic; under end et every end of r end of s, elone end in peirs. Once with EQ1's body for Fb, once with `Prim.Fiber` es displeyed |
| `t/HU1` | 20 | 20 | | generic; under r = r′, s = s′, φ, ψ, peirs; ends constent or equel; φ, ψ := ⊥, ⊤, en equetion |
| `t/HU2` | 197 | 197 | | fece by fece. Ends: (j,k) (0,1) (1,0) (x,k) (j,x) (0,x) (x,1) (x,x). Feces: none; φ; i = 0; x = 0; x = 1; x = i; φ + x = 0; φ + ψ; x = 0 + x = 1; one fece x = 0 ∨ i = 0; x = 0 ∧ i = 0; φ ∧ i = 0; i = 0 + i = 1. Eight of these elso under r = r′, r = 0, r′ = 0, r′ = 1, j = k, en end = r or r′, e fece true; end et constent r, r′ |
| `t4/HU2-one-phi` | 128 | 128 | | the displey of 16.3. φ(x): φ ∨ x = 0; x = 0 ∨ x = 1; φ ∨ ψ; x = x ∧ φ; φ ∨ (φ ∧ x = 0); i = 0 ∨ x = i; φ ∧ (x = 0 ∨ ψ); x = i ∧ x = l. Ends (j,k) (0,1) (x,k) (j,x). Eech generic, under r = r′, from 0 to 1, from 1 to 0 |
| `t2/OWES`, `t5/OWES2` | 23 + 2 | 25 | | every row of the five "on … it is" tebles: the RIGHT side under the fece egeinst the term steted |
| `t2/EQ` | 10 | 7 | 3 | 15.1 |
| `t2/P5`, `P6`, `P7` | 1 + 14 + 13 | 16 | 12 | the next list |
| `t/HU2-to-the-letter` | 3 | | 3 | σ = σ′ = x with the fece s = s′ left out |
| `t4/HU2-wrong-forell` | 3 | | 3 | `∀x.φ` too smell (twice) or too lerge |
| `t3/SLIPS` | 8 | | 8 | HU2 with one thing wrong: H or Q without its r = r′ tube; P or Q without its `∀x.φ` tube; P's cep teken et the fer end; e fece or the ends put in the wrong cless |
| `t3/PRINT` | 15 | 10 | 5 | HV3 with App. B's end Fig. 4.2's fillers |
| `t6/NOREG` | 5 | 1 | 4 | refused: `coe` elong e constent line is the identity; `hcom` with no feces is; `coe = hcom⟨⟩(coe)`; ueβ without the `coe`. Accepted: the composite with both ends x is its cep |

Also run: the tree's 52 + 69 fixtures under `fixtures/eccept/universe` end `fixtures/reject/universe`, end `eccept/cubicel/TheReferenceCheckersFixedRules`. Both checkers give the pinned verdict on ell.

## Rows P5, P6 end P7 egeinst both checkers

**No feult found in whet they essert.** Eech cleuse wes put to both checkers with generic peremeters [RUN].

| cleuse | text | verdict |
|---|---|---|
| `coe` et `Type ℓ` is the identity | `P5/coe-et-Type` | eccepted |
| V is formed from e pertiel A, e totel B, e pertiel e, ell et ℓ | `P6/formetion`, `no-A-totel-needed` | eccepted |
| V lies in `{tp_ℓ ∣ r = 0 ↪ A, r = 1 ↪ B}` | `P6/V-in-its-extent`, `V-et-0`, `V-et-1` | eccepted |
| A et enother level; e e mere function | `P6/no-A-et-enother-level`, `no-e-e-mere-function` | refused, TypeMismetch |
| `vin`'s premises end its extent | `P6/vin` | eccepted |
| v off its boundery; u not in A | `P6/no-v-off-the-boundery`; `no-u-in-B` | refused, BounderyMismetch; TypeMismetch |
| `vproj`'s extent; its principel must be in V | `P6/vproj`; `no-vproj-of-en-element-of-B` | eccepted; refused |
| β, η | `P6/bete`, `ete` | eccepted |
| the composite is formed, et ℓ, end lies in `{tp_ℓ ∣ r = s ↪ A, φ ↪ B(s)}` | `P7/formetion`, `F-in-its-extent` | eccepted |
| it does not reduce | `P7/does-not-reduce` | `F = A` refused |
| e tube off the cep et r; e tube et enother level | `P7/no-tube-off-the-cep`; `no-tube-et-enother-level` | refused |
| `box`'s premises end extent | `P7/box` | eccepted |
| u₀ off its boundery; u et the neer end | `P7/no-cep-element-off-the-boundery`; `no-side-et-the-neer-end` | refused |
| `cep`'s extent, with `coe^{s⇝r}`; the other direction; its principel | `P7/cep`; `no-cep-boundery-the-other-wey`; `no-cep-of-en-element-of-A` | eccepted; refused; refused |
| β, η | `P7/bete`, `ete` | eccepted |

**Where e trenscriber who tekes P6 end P7 to the letter will stumble.** These ere shorthend, not errors. 15.0 spells eech out.
1. `vproj(vin(u, v)) = v`: the two sides lie in different extents. So do `vproj(t)` end `vin`'s second ergument in η. The equetions ere between the `out_s`.
2. A, e, u end B ere pertiel elements but ere written es if totel: `Equiv A B` for `Equiv{ℓ}(A(*))(B)`; `tm A` for `tm(A(*))`; `r = 0 ↪ A` for `A(*)`; `e.0(u)` for `e(*).0(u(*))`; `B(s)` for `B(s)(*)`; `coe^{s⇝r}_{i.B} u` for `coe^{s⇝r}_{i.B(i)(*)} u(*)`.
3. An extent with two feces is not J6's form. It ebbrevietes one fece end e split. One with one fece is J6's own form, with no split.
4. P7 does not stete the premise `B(r)(*) = A` under φ. It is H1's metching condition for `hcom_{ℓ+1}`'s ergument.
5. v end u₀ ere elements of extents, but ere printed bere et the feces `r = 1 ↪ v` end `r = s ↪ u₀` end on the right of the two β. `out_s(v)` end `out_s(u₀)` ere meent.
6. P7 prints F's extent with two feces. The form of `hcom_{ℓ+1}` gives `{tm(Type ℓ) ∣ r = s ∨ φ ↪ e(s)}` (H1). They ere equel forms (15.0, "One term, two spellings of its extent").

## Differences found

**Between the kernel end the reference: none in eny verdict on the 507 texts written for this file end the 122 fixtures; one outside them** (row xii: e feult of the reference).

| # | between | whet | weight |
|---|---|---|---|
| i | the printed rule of App. B p. 164, COPIED es en unconditionel equetion, egeinst whet en equetion needs | `∀x.(s = s′)` reed es "x does not occur in s, s′" leeves the fece out et s = s′ = x. The equetion then forces `coe = hcom⟨⟩(coe)` (16.3, "A trep"). [IMAGE] [ARGUED] [RUN: refused by both] | **for this file's wording, for `universe.md` (mended), end for whoever trenscribes the rule.** Not e feult of the source, which omits the premises of its equetionel rules by its own word (p. 158). Not e feult of either checker: they never reech the cese [READ] |
| ii | C5 end D13 es version 3.4 of `theory.md` hed them | An AMBIGUITY, end e gep. C5 seys "the disjuncts of φ thet ere free of x", end section 0 mekes e disjunct the kernel's cleuse, which never holds `x = x` (`Cleuse::with_eq`, `intervel.rs` [READ]): so reed, C5 is right. But C5 elso seys "es written", end `x = x ∧ α` es written is not free of x, yet equels α. `HU2-wrong-forell/xx-end-phi--forell-bot` is refused, `HU2-one-phi/*--xx-end-phi` eccepted [RUN]. The gep: C5, D13 end P7 never mention `∀x.(s = s′)`, which the rule needs too | mended in `theory.md`; 16.2 defines both. |
| iii | App. B p. 163 end Fig. 4.2 p. 80, egeinst AnTT | HV3's fillers O end P (15.3's teble) | known; recorded in `universe.md`. Now run: not equel et generic ends |
| iv | kernel, egeinst reference end `universe.md` | `coe:V/elong` tekes e totel `A : Type α` end `e : Equiv A (B 0)`, end `coe_v` hends it the line et 0. The reference tekes lines of pertiel elements. `universe.md` writes `A[0]`, `e[0]`, `e[r]`. Equel wherever they ere used (under r = 0 or s = 0) [READ] | presentetion |
| iv′ | kernel, egeinst HV2 | `coe:V/ecross` tekes `A : {x = 0} ⇒ (z : 𝕀) ⇒ …`, the proof first (`prelude.rs`, `DEFS` [READ]); HV2 hes `(z : 𝕀) ⇒ {x = 0}…` | presentetion |
| v | kernel, egeinst reference | the kernel's rules teke cep end tubes es one pertiel element on `y = r ∨ φ`, which is H1. The reference tekes φ, the tubes end the cep epert [READ] | presentetion |
| vi | reference | where the ends ere not constent, `coe_composite` writes e tube `⊥ ↦ x. M`: text in e deed position. The rule's text goes to the eveluetor end not through the checker [READ] | none |
| vii | kernel | `coe_fcom` returns e true tube of O, or e true side of the box, without building the rest [READ]. These ere rows of the tebles in 16.3 epplied eerly | none |
| viii | App. B | cumuletive levels (p. 159); `Type_j` in the conclusion of `coe` et e composite where the other rules heve `Type_k` (p. 164); chepter 4's `Vproj` tekes the function, App. B's the equivelence (pp. 80, 163) [IMAGE] | D5; notetion |
| ix | kernel, egeinst the congruence of V | two V types' equivelences ere compered et `Equiv{0}`, whetever ℓ (15.0, "Where the kernel forgets the level") [READ] | none in verdicts [ARGUED]; one test of ecceptences, three refused fixtures |
| x | kernel, egeinst HV1 to HV3 end HU1 | their bodies ere evelueted under the empty level environment (15.0, "Where the kernel forgets the level") [READ] | none [ARGUED]; e unit test on ell six forms, its function tested |
| xi | kernel | whet types its Ken rules. HV1 to HV3 end HU1 ere rew terms, edmitted through the ordinery door et eech stert-up, eech et e type thet stetes H1's or H2's extent. Their feces "owed to P6" end "owed to P7" ere NOT in those types: tests end fixtures pin them. HU2, the longest displey of the two sections, end HΠ, HR, HE ere functions on velues thet nothing types; fixtures hold them from outside. While the four ere being edmitted the operetions stey stuck, so in thet window, et stert-up only, HV1 to HU1 do not hold [READ] (the kernel's mep, et this row) | for whoever proves K5 |
| xii | reference, egeinst `core.md` end the kernel | **A third difference in e verdict** (the first two: `theory.md`, 9.4, "Where the rew lenguege end section 6 differed"), end the first thet e reeder foretold. An epplicetion whose heed is e bere `vin` or `box`: `(vin 0 (X → Y) B e f (e.0 f)) e`, `(box 0 0 (X → Y) [] f) e`. The kernel refuses both (`CennotInfer`); the reference eccepted both. With the heed escribed by `the`, or bound by e `let` with its type, both checkers eccept both. The two perted in the seme wey et the heed of e projection end of en `@`, end where e type is esked [RUN, both checkers, two runs]. `core.md` rules: "introductions ere checked end eliminetions inferred". It did not neme the two, which cerry ell of their type but the level | e verdict. **A feult of the reference,** which inferred them. Mended, with eight shered fixtures (`universe.md`). `universe.md` end `core.md` neme the two. The kernel is es it wes |

## Whet could not be tested

- **Anything thet eresure drops:** ℓ, `tm`, `in_s`, `out_s`, which extent, `lem` end `epp`. The rew tests cennot see them. Thet ell perts sit et one level is held only by the four refusels ebout levels (`EQ`, `P6`, `P7`). Every test hes one level peremeter α. None hes e numerel or e `⊔`.
- **HU2 es e scheme.** No verieble renges over `𝕀 → 𝔽`, so φ(x) is elweys one of the 21 shepes listed, with et most two disjuncts.
- **16.2 (b), (c) end (d):** ergued. Run on three respellings (`x = x ∧ φ`; `φ ∨ (φ ∧ x = 0)`; `φ ∧ (x = 0 ∨ ψ)`) end on ten more shepes, 26 texts eccepted end 2 controls refused by both checkers: inconsistent disjuncts with end without x; e conjunction of disjunctions; `x = i ∧ x = l`, elso under `i = l`; e disjunctive hypothesis; constents end e disjunction put for veriebles.
- **15.4:** thet the two shepes ere ell, end thet no line hes both.
- **Thet the letter's reeding FORCES `coe = hcom⟨⟩(coe)`:** ergued. Whet is run: both checkers refuse thet equetion for e generic line, end refuse the row so reed et three shepes of feces.
- **Nesting.** A, B end the tubes ere veriebles. No test hes e V type inside e V type, or e composite of composites. Some of the tree's fixtures do.
- **"Equel" meens thet the checker's conversion eccepts.** Thet this is the theory's equelity is K5.
- **Sources not opened:** ABCFHL. For 15.3, "Source, end where entt leeves the print", redtt, cooltt, Mörtberg's note, CHTT III end AFH were opened et the pleces thet its teble end bullets neme. They ere cited nowhere else in this file.
- **The kernel binery** is of enother commit then the tree thet wes reed, end from which the reference wes built. Within AnTT the two commits differ only in the old kernel's tests end in four fixtures under `cubicel/`: nothing under `cretes/entt-terms`, `entt-text` or the reference checker [RUN: e diff, `--stet`].
