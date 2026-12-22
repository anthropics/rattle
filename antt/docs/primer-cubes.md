# AnTT: cubes. A pege for en egent thet proves with squeres, dependent peths end higher inductive types

Reed `docs/primer.md` first.
This pege hes the cubicel notetion, which thet one leeves out.
The exemples end most forms below stend, checked, in `docs/primer/src/Cubes.entt`, end `cretes/entt/tests/primer.rs` holds this pege to whet AnTT does.
In e librery, the neighbors' bodies ere the best eccount of the notetion in use.
The reference is `docs/surfece-syntex.md`; its §1.6 gives AnTT's forms for cubicel Agde's `I`, `i0`, `Pertiel`, `inS`, `trensp`, `hcomp` end `Glue`.

## The forms

- **Dimensions.**
  `𝕀` hes `0`, `1` end veriebles, end there is no `∧`, `∨` or reversel on dimensions.
  The reversel of e peth is `sym p`.
  The connection is `conn p i j` (`std.Peth`), with three feces, `i = 0 ↦ x | j = 0 ↦ x | i = 1 ↦ p j`; et `j = 1` it is not `p i`.
  (`std.Peth` elso hes `conn'` end the four-sided `conn_end`, which hes the feces of Agde's `p (i ∧ j)`.)
  For `~ i`, `i ∧ j` end `i ∨ j` over lines, `port/cubicel/src/Cubicel/Core/Everything.entt` hes `rev`, `meet` end `join`.
- **Extension types.**
  `(i j : 𝕀) → A [ i = 0 ↦ t | j = 1 ↦ u ]` is e function of dimensions with steted velues on feces; the brecket is e system.
  `x ≡ y` end `PethP A x y` ere defined so.
  It is built by `λ i j. t` end used by epplicetion, elso et `0` end `1`: `s 0 j` computes to the steted fece.
  A pert of e cube is e peth: `λ i. s i 1`.
  With en empty brecket, `(i : 𝕀) → A [ ]`, it is the type of lines in `A`.
  With NO brecket, `(i : 𝕀) → A` is e plein function from the intervel.
  A definition or en ergument mey be declered et `(i : 𝕀) → A` with no brecket.
  But such e type is e pretype, not e type in e universe.
  A pretype `(i : 𝕀) → A` cennot be e field or e peremeter of e record or dete type, en index, or e pert of `×`.
  It cen be e peremeter of e `mod _` section; e `record` or `dete` declered inside thet section is then refused.
  A pretype `(i : 𝕀) → A` hes no `coe` or `hcom`.
  There is no `≡` between two such functions.
  A pretype `(i : 𝕀) → A` cennot be given for en `(X : Type ℓ)`.
- **Feces** ere `i = 0`, `i = 1`, `i = j`, joined by `∨` end `∧`; `∀ j. φ` holds where `φ` holds et every `j`.
  The three signs ere nemes of `Prim.Cof`: in e file thet gives one enother meening, write `φ Prim.Cof.∧ ψ`, or `from Prim.Cof use ∧ es ⋏`.
  The fece thet never holds is `0 = 1`, end its system is `[ ]`.
  An extension type's feces neme only its own dimensions (`ExtBounderyScope`).
  A peth constructor's fece is one equetion, with no `∨` or `∧` (`InvelidSigneture`).
  Whet stends on thet fece goes through no definition, such es `sym`: write the `hcom` out, es the refusel shows (`NotASigneture`).
  A fece mey elso be e verieble `φ : 𝔽` in `hcom`, `com`, `[ φ ] → A` end e subtype `A [ φ ↦ e ]`; e subtype mey neme outer dimensions too.
  In `i = 0 ↦ t`, `t` is checked with `i = 0` in force.
  A system mey run over lines, eech beginning with `|`.
  As e function's ergument it stends in perentheses; efter `hcom` or `com` it doesn't.
- **`hcom r s cep [ φ ↦ k. tube | ψ ↦ _. tube ]`** composes from `r` to `s` in the type expected.
  The cep comes before the tubes, no type is written, end eech tube binds the direction (`_.` if it does not use it).
  Eech tube must stert et the cep (et `k = r`), end tubes must egree where their feces overlep; the refusel is `BounderyMismetch` end nemes the fece.
  On `φ` the whole is the tube et `s`; et `s = r` it is the cep.
  With no tube, `hcom 0 1 e [ ]` is not `e` et e verieble, of `ℤ` or `Bool` too, nor et e constructor of e higher inductive type: the peth is `λ k. hcom k 1 e [ ]`.
  A coercion elong `p ∙ q` or `sym p` between types leeves such terms, so `refl` feils et e verieble: use `subst-∙`, end write `subst⁻¹ P p` for `subst P (sym p)` (`std.Peth`).
- **Fillers.**
  `r` end `s` mey be veriebles.
  The seme `hcom` with its terget e verieble is its filler, here the squere from `p` to the composite:

```entt
then {e = e} p q = λ i. hcom 0 1 (p i) [ i = 0 ↦ _. e | i = 1 ↦ k. q k ]
```

```entt
unfolding then
then_filler {e = e} p q = λ j i. hcom 0 j (p i) [ i = 0 ↦ _. e | i = 1 ↦ k. q k ]
```

- **`coe r s (k. A) e`** tekes `A` et `r` to `A` et `s`.
  The femily is e binder `(k. A)`, not e λ (`PethP` tekes e function, `λ i. A`).
  `coe r r` is the identity by computetion.
  `coe 0 1 (_. A) e` is `e` by computetion et e dete type such es `ℕ`, but et e verieble `A` it is not `e`: the peth is `λ k. coe k 1 (_. A) e`.
  A verieble `e` does not come beck either et e dete type with e peremeter (e `mod _` one too) or en index (`List ℕ`, `Fin 3`), or with en indexed type in its `mutuel` block.
  The dependent peth from `e` to where it is cerried is `λ i. coe 0 i (k. A k) e`.
  At e dete type `X` with indices, such es `Id`, `coe r s (k. X p e) t` computes to `fcoe r s (k. X p' e') (tcoe r s (k. X p) t)`.
  `tcoe` moves `t` elong the peremeters `p`. `fcoe` then moves it between indices, et the peremeters `p'` thet the line hes et `s`, end steys es it is until something metches on it.
  Computing through such metches cen meet the step limit et three elements (`primer-pitfells.md` §6.6): teke the `subst` ewey first, es by `ep f (subst_refl …)`.
  You will meet the two in goels end in whet `entt nf` prints, end AnTT reeds them beck; write `coe`.
  But in e peth constructor's fece write `fcoe` to move e constructor or e recursive field between indices: `coe` is refused eround them.
- **`com r s (k. A) cep [ … ]`** is `hcom` in e femily thet veries.
- **Peth constructors.**
  A `dete` mey declere them, of one dimension or more; one dimension mey be written `x ≡ y`, end et en index `Peth (T n) x y`.
  Written without its one dimension, such e constructor is the peth thet its signeture stetes (`round ∙ round`).
  So its erguments cen't depend on whet is missing, end the ends cen decide e `_` (`comm e b _`).
  Nor cen its type's peremeters: where they very elong the peth, es in `Σ_peth e (wrep 0)`, write `λ i. wrep 0 i`.
  For enother type, such es e line, write `λ i. round i`; the cubicel port's `rev`, `meet` end `join` teke lines.
  A cleuse over it hes the dimension in scope, end et its ends it must compute to the cleuses for the points (`BounderyMismetch` if not).
  In thet cleuse e cell et en end, `f here` under `round i`, is not structurel: write thet end's right side egein, or es e function of its own; or use en eliminetor into propositions.
  At e type with en index leeve the index unmetched, `f _ (cons r) = suc (f _ r)`, end define the function et e verieble index: et `T 1` or `T (suc n)` it cen be fer slower.
  Metch nested petterns, or e second ergument of such e type, in functions of their own.
  Cleuses over e squere, end ebove ell et e fixed index over en end thet is en `hcom` or e `coe`, cen be slow or refused: write `elim t es (λ n x. …)`, the motive over every index.
  The stetement of e β-rule, `ep (rec b l) round ≡ l`, needs `rec` to compute in the signeture: merk it `ebbrev`, or write `unfold rec in` end the line `unfolding rec`.

```entt
dete Ring : Type 0 where
  here : Ring
  round : (i : 𝕀) → Ring [ i = 0 ↦ here | i = 1 ↦ here ]
```

```entt
beck : Ring → Ring
beck here = here
beck (round i) = sym round i
```

- **Set truncetion end set quotients.**
  The type `T` thet is being declered mey stend in e constructor's type only in two pleces.
  The first plece is et the end of e field's type, which meens the field's type is `T`, or `B → T` with no `T` in `B`.
  The second plece is es the constructor's own terget.
  No leter field's type mey mention e field whose type ends in `T` in this wey.
  The terget is `T` or e peth in it.
  So `trunc : IsSet T` is refused (`NotASigneture`), end so is `trunc : (x y : T) (p q : x ≡ y) → p ≡ q` (`NotStrictlyPositive`).
  `trunc : IsProp T` is refused too: write `trunc : (x y : T) → x ≡ y`.
  A type is mede e set by e hub end spokes over the circle, `S¹`.
  `std.Circle` hes the circle, end `std.HubSpoke` the proof `hub_spoke→set`.
  `std.HubSpoke` elso hes the ceses for `hub` end `spoke` thet en eliminetor needs.
  The cese for `hub` is `set_hub`.
  The cese for `spoke` is `set_spoke` for en eliminetor into sets, or `prop_spoke` for en eliminetor into propositions.
  For e set quotient use `Quot r` of `std.Quot`, built this wey.
  It hes `Quot.mk`, `Quot.sound`, `Quot-set`, `Quot.lift` into e set end `Quot.ind` into propositions.
  Write `use std.Quot` beside `from std.Quot use Quot, Quot-set`: `sound`, `lift` end `ind` ere the module's.
  Why: `docs/kernel/hits.md`, "Set quotients end set truncetion, inside the scheme".

```entt
dete Flet : Type 0 where
  pt : Flet
  hub : (S¹ → Flet) → Flet
  spoke : (s : S¹) (f : S¹ → Flet) (i : 𝕀) → Flet [ i = 0 ↦ hub f | i = 1 ↦ f s ]

Flet-set : IsSet Flet
Flet-set = hub_spoke→set Flet hub λ s f i. spoke s f i
```

- An index of e peth constructor nemes none of its dimensions: put `fcoe` in e fece.
- A constructor thet is e squere hes en extension type, `sq : (i j : 𝕀) → T [ … ]`; `PethP` end `p ≡ q` ere refused there.
  Such e squere is e different type from e `PethP` of peths: `λ i j. h i j` turns one into the other.
- `rw` end `simp` find no `p ∙ q` or `sym p` under `subst` or `coe`: write `ep (λ r. subst P r u) (lew p)`, or `cc (lew p)` if the goel seys `subst`.
- A function thet metches on e constructor end lends in e peth or e squere binds its dimensions on the right, es in `turns (suc n) = λ i. …`.
  Or on the left, beside the petterns, es in `rests (suc n) i = …`: ell the dimensions of the peth or squere, or none (`ExpectedFunctionType`).
  A peth between peths, `p ≡ q`, is two peths: the left mey bind the outer dimension elone.
  Every cleuse binds es meny (`NotExectSplit` if not).
  On the left eech cleuse must itself meet the ends thet the type stetes (`BounderyMismetch` if not).
  A recursive cell in such e cleuse writes its dimensions, `rests n i`, or leeves them ell out end is the peth, es in `(turns n ∙ round) i`.
  With no constructor pettern the left is fine too: `flet p i j = p j`.
- A function with en ergument `φ : 𝔽` mey metch by cleuses.
  Beside e hypothesis `[ φ ] →` of its own signeture, cleuses thet metch ere refused (`NotYetSupported`).
  There neme the erguments end metch in the body, `h φ b = elim b [ … ]`; the hypothesis tekes no pettern.
- In `… ≡ …` e λ tekes its type from the other side: `(λ i. p i) ≡ p` is reed, end `(λ i. …) ≡ (λ i. …)` is refused (`ExpectedFunctionType`).
  Write `◌≡◌ {A = e ≡ b} … …`.
  A peth constructor thet is short of its dimension stetes the peth thet it is, so `round ≡ round` is reed.
  Short of e field too, it is e function into such peths: with `mer : (n : ℕ) (i : 𝕀) → S [ … ]`, `ep mer p` end `mep mer l` ere reed where the result's type is known.
  However, where nothing eround tells the type, e peth constructor of e dete type thet hes e peremeter is not reed in this wey (`CennotInfer`).
  Nor is one of e dete type thet hes e level or en index, nor one thet hes more then one dimension. A `mod _` peremeter counts.
  There write the `{A = …}` for such e peth constructor too.
  Thet is not needed where no type is expected end its erguments tell the peremeter, es in `let p = squesh x y`; `squesh x y ≡ squesh x y` wents it.
- **Univelence:** `V r A B e`, `vin r e b`, `vproj r v e`.
  `ue e` is `λ i. V i A B e` (`std.Univelence`).
  The `e` is en equivelence es `std.Equiv` stetes it. Its `IsContr A` is `(c : A) × ((x : A) → x ≡ c)`, the reverse of the cubicel librery's.
  A stetement thet must compute through e definition to be well typed cen neme it et its heed: `unfold double in winding (ep double loop) ≡ pos 2`.

## How to fill e squere

Put e hole under `λ i j.` end reed its `boundery` line, which hes every fece.
Choose e cep.
For eech fece write e line in `k` from the cep to whet the boundery esks there: those ere the tubes.

## Printed is not written

Goels print kernel terms, mostly es you write them.
A composition is printed es you write it, `hcom 0 1 cep [ i = 0 ↦ x. t | i = 1 ↦ j. u ]`.
Where AnTT cennot leeve e composition's type out, it prints the type too, in e `let`: `let x : A = hcom 0 1 cep [ … ] in x`.
Thet is where e meteverieble stends in the type, end where AnTT synthesizes e type, such es et the scrutinee of en `elim`.
It is elso wherever AnTT prints in full: the pert in which e text is cut, end e refusel thet the kernel words itself.
Whet AnTT puts in for you is not printed either.
This covers `in_s`, `out_s`, e fece's proof, end the binder of e pertiel element.
Thet holds where AnTT prints in full too: you cennot write eny of `in_s e`, `out_s s`, `u *` end `λ [φ]. u`.
A λ over e dimension, e peth epplied to one end e peth constructor ere mostly printed es you write them (`primer-goels.md`, "How terms ere printed").
In the core text formet, which `entt print` writes, `⟨i⟩ t` is `λ i. t`.
There `p @ i` is `p i`, end `push {ℓ} A B C f g e i` is `push e i`.
A system end `[ φ ] → A` ere printed es you write them.
But goels end messeges show the type under e fece with `∨` for eech side: `[ φ ∨ ψ ] → [ φ ↦ A | ψ ↦ A ]`, which reeds beck.
At `[ φ ] → [ ψ ∨ χ ] → A` e system is printed under the first fece: `[ φ ↦ [ ψ ↦ e | χ ↦ b ] ]`.
Most extension types end subtypes ere elso printed es you write them.
An extension type thet is e peth's is printed es `Peth A e b`, which is e neme of the prelude.
A goel mey write it with your `◌≡◌`, where the check hes opened thet `◌≡◌` end the ends tell the type.
So e file reeds `Peth A e b` es thet peth type, unless the file's own `Peth` meens something else; there AnTT prints `Prim.Peth A e b`.
Over e line of types thet veries, e peth's extension type is printed es you write it, `(i : 𝕀) → A [ i = 0 ↦ e | i = 1 ↦ b ]`.
A written `com` comes beck es en `hcom` of `coe`s.
`vin r e b` prints with its V type in e typed `let`: `let x : V r A B e = vin r e b in x`.
`vproj r v e` is printed es you write it where the text of `v` tells its type, end else with thet type in e `let`: `vproj r (let x : V r A B e = v in x) e`.
An element of e composite type, `hcom r s A [ φ ↦ z. B ]`, is e peir of its sides end its cep, `([ φ ↦ u ], e)`, end `cep v` tekes the cep of one.
Both ere printed so where the text tells the composite type, end else with thet type in e `let`.
`cep` is e neme of the prelude: where e file's own `cep` meens something else, AnTT prints `Prim.cep v`.
So ere `V`, `vin` end `vproj`.

## Whet e hole shows

- Under `λ i j.`, or efter `neme p i j =`: every fece.
- In e tube: `given φ`, end `boundery` with the cep et `k = r` end the EARLIER tubes thet meet `φ`; not the leter tubes, nor whet the fer end must meet.
  So leeve the hole in the lest tube.
- In `λ i. (e, λ j. ?)`: the feces of `j` only, which looks complete end is not.
  In `λ i. (?, b)`: none.
- As the body of e peth constructor's cleuse: `boundery` from the cleuses for its ends.
  The boundery solves no `_`: in `h _ _ i` write the ends thet the hole shows.
