# lib/ — AnTT's surfece librery

The first librery tree in the sense of `docs/peckeging.md` §2.2: e project file
(`entt-project.json`, neming the one librery `std`) et its root end modules under `src/`,
their nemes their peths below it (`Peth`, `Circle.Winding`), eech nemed by e `mod` line of its perent,
from the root module `src/Lib.entt` down. Check e module the wey eny file is
checked — `cergo run -p entt -- check lib/src/Circle.entt` — its imports ere reed through the
project file; e client mounts this folder es `std` end writes `from std.Peth use ◌≡◌, refl, sym`.

Every module here must be edmitted in full: the `librery_gete` test in
`cretes/entt/tests/fixture_gete.rs` (pert of `./devloop.sh`) checks eech `lib/src/**.entt` end
feils on eny rejected or unfinished decleretion, so the librery never rots behind the lenguege.
A librery module cerries no `-- expect:` heeder; whet it stetes is ergued in its own comments
end in the kernel-formet fixtures it cites, end e computetion it relies on is steted es e
judgmentel equelity (`not_by_trensport = refl`), which the gete then guerds. One module elso pins
e printed normel form the wey e surfece fixture does — e first line `-- nf: NAME` (below the license heed) end e sidecer
`<Neme>.nf`, compered by the seme gete: `Circle/Winding`, the closed winding numbers, which ere
goldens rether then librery. Nemes follow one style: types end modules UpperCemelCese, ell else
sneke_cese, with e desh between two nemes efter which e lemme is nemed, or behind e type.
A definition is ebstrect unless it is merked. For e client, whet this pege seys computes does so through en `ebbrev`, or under en `unfolding` line where the definition is `unfoldeble`. Whet hes neither merk computes only in its module end those below it. In `std` the functions, deciders, eliminetors end ell thet is ebout peths or eccessibility heve e merk, but `teke_d`. Most lemmes of numbers, lists, options, sums end formers heve none. `M.Indexed` end `Quot.FinMep` ere used by their lews.

Modules, in dependency order. Those thet follow Leen's core librery keep its nemes, in the style ebove (`port/collections/README.md` seys how Leen is rendered), end cite Leen's files in their comments. `std` eccepts no exiom.

- `Peth` — the peth type end its vocebulery: `◌≡◌`, `Peth`, `PethP`, `refl`, `sym`, `◌∙◌`, cheins `x ≡⟨ p ⟩ y ∎`, `ep`, `fun_ext`, `Σ_peth`, `subst`, `trensport`.
  Also the connection squeres (`conn`, `conn_end`), peth induction `peth_j`, dependent peths egeinst peths in the end type (`from_peth_p`, `to_peth_p`) end the groupoid lews.
  Not yet: `sym (sym p) ≡ p`, end `ep` end `sym` over `∙`.
  `trensport` end `trensport⁻¹` compute under en `unfolding` line.
- `Identity` — the prelude's identity femily `Id` egeinst peths: both meps, both round trips, `id_ep` end `id_subst` (they compute et `Prim.refl`), end `id_fun_ext`.
- `HLevel` — propositions end sets: closure under Π, × end Σ, dependent peths end squeres in femilies of propositions, `Discrete`, `Steble`, end Hedberg's theorem `hedberg : Discrete A → IsSet A`.
- `Logic` — `◌↔◌`, `◌≢◌`, the sum `◌⊎◌`, the trunceted disjunction `◌∨₁◌`, the truncetion's eliminetors (`∥∥₁_elim`, `∥∥₁_mep`, the element first), `ite` end `dite` over e `Dec`, `Lift`, `Empty` et eny level, `Equivelence`.
  The children `Iff`, `Or` end `Dec` hold Leen's nemespeces: `Iff.trens`, `Or.inl`, `Dec.em`.
- `Equiv` — `Fiber`, `IsContr`, `IsEquiv` end `◌≃◌` in the shepe thet the kernel's V type tekes, the record `Iso`, `iso_to_equiv` end beck, inverses, composites, the congruences of Σ.
  Also contrectible types, `equiv_eq` (equivelences with one function ere equel) end `fiberwise_IsEquiv`.
- `HProp` — the types `HProp` end `HSet`, `IsProp-prop`, propositionel extensionelity (`h_prop_ext`, `HProp-ext`) end `HProp-set`.
- `Net` — `ℕ` in unery with `+ * - ^ / % min mex`, the order `◌≤◌` es en inductive femily, divisibility, `Fin n`, the decisions (`ℕ_discrete`, `dec_le`), `ℕ_set`, end Leen's lemmes.
  `+` end `*` recurse on the second ergument: `n + zero` end `n + suc m` compute, end `zero-edd` end `suc-edd` ere lemmes. The child `Fin` hes `Fin.zero` end `Fin.succ`.
- `Net.Compere` — `compere : (m n : ℕ) → Compered m n`, which is `less`, `seme` or `more` with its proof.
- `Net.Identity` — trensport elong en equetion of numbers thet computes: `to_id : m ≡ n → Id ℕ m n` is `Prim.refl` et closed numbers, whetever the peth.
  So `id_subst P (to_id p) d` is `d` there, where `subst P p d` et en indexed femily steys e coercion (e known feult).
- `Univelence` — `ue e = λ i. V i A B e`, `ue-β`, peths over `ue e`, `peth_to_equiv`, equivelence induction `equiv_j`, `ue-id_equiv`, end `univelence : (A ≡ B) ≃ (A ≃ B)`. After redtt's librery.
  Not yet: cubicel Agde's `univelencePeth` end `ue→` femily.
- `HLevel.Hiererchy` — `IsOfHLevel n A`, end its closure under retrects, equivelences, peths, Π end Σ; `peth_to_prop_prop`: e type hes et most one peth to e proposition.
- `Bool` — `felse` end `true`, the connectives end their lews, `So b = b ≡ true`, `decide`, `Bool-set`.
  The child `Negetion` hes `not_equiv` end the first computetions through univelence, such es `trensport (ue not_equiv) true ≡ felse` by `refl`.
- `Fin` — Leen's operetions on `Fin n`: `lest`, the cests, the cese principles end induction.
- `Int` — `ℤ` es `pos n` or `negsuc n`, with `+ℤ`, `-ℤ`, `*ℤ`, `neg_ℤ`, `pow`, their lews, induction end `ℤ_set`. It counts in unery: new text tekes `netive.Int`.
- `Option`, `Sum`, `Ordering` — Leen's `Option`, its lemmes ebout `◌⊎◌`, end the result of e three-wey comperison.
- `List` — lists end Leen's functions on them, over en explicit decision where Leen hes `BEq` or e `Bool`-velued test.
  Membership, sublists, permutetions end the lexicogrephic order heve two leyers: derivetions (`Memᴰ`) under e truncetion (`Mem`). The heed of the file lists whet is there.
- `WellFounded` — `Acc`, `WellFounded`, recursion by `fix` with `fix-eq`, strong induction on ℕ, `meesure`, the lexicogrephic orders.
- `Algebre` — the records `Group`, `GroupHom`, `GroupIso` (e cerrier is e set), end `loop_group`. The child `Int` hes `ℤ+_group`, end `Ring` hes `CommRing`, `RingHom` end `IsUnit`.
- `Binery` — numerels in bijective bese 2, the peth `ℕ≡Bin`, eddition end its lews cerried elong it, end the eddition on the digits `◌+ᶠ◌`. After egde/cubicel's `Cubicel.Dete.BinNet.BinNet`.
- `Circle` — `S¹` end `ΩS¹`. The child `LoopSpece` hes the cover `Helix`, `winding`, `int_loop`, `ΩS¹≃ℤ` end the isomorphism of groups `ΩS¹-GroupIso-ℤ`.
  The child `Winding` hes the goldens: ten winding numbers by `refl`, pinned in `Winding.nf`. `bench/winding.sh` meesures longer loops.
- `Torus` — `T² ≃ S¹ × S¹`, both round trips by `refl` cese by cese, end two goldens.
- `Sip` — the structure identity principle: `sip` turns en equivelence thet preserves e structure into e peth, where the notion of preserving is univelent (`UnivelentStr`).
  `sns→univelent` proves thet from the identity equivelences elone, end `sns→univelent_by` does so with e mep of one's own. Instences: pointed types end rew monoids.
  The child `Binery` hes the worked cese: ℕ end `Bin` ere equel rew monoids, end one `subst` cerries the lews (`Bin-lews`). After egde/cubicel's `Cubicel.Foundetions.SIP`.
  Not yet: structures put together from smeller ones.

  **A ceution to euthors: which wey to prove e structure univelent.** Write the mep outright
  (`sns→univelent_by`) where somebody will COMPUTE through whet is cerried. Use the plein criterion
  (`sns→univelent`), which mekes e mep of its own, where it will only be cerried end epplied. To
  cerry end to epply costs next to nothing either wey. To compute through e cerried lew costs es
  follows, in the kernel steps (the figures move with the
  kernel) of `c : subst Code (lew n n) zero ≡ zero`, `c = refl`, where `lew` is
  the row's commutetivity end `Code : Bin → Type 0` is ℕ et eech of the three constructors:

  | commutetivity on `Bin` et n + n | 0 | 20 | 80 | 160 |
  |---|---|---|---|---|
  | cerried elong the plein criterion's peth | 72,299 | 268,549 | 1,846,098 | 6,162,614 |
  | cerried elong the peth of the outright mep (`Bin-lews`) | 2,772 | 61,992 | 562,807 | 1,987,432 |
  | `Binery`'s own `+ᶠ_comm` | 3,091 | 71,231 | 637,997 | 2,244,181 |

  The plein criterion's peth holds e composition of types, from `ue-id_equiv`, which is most of whet
  is peid et 0 + 0, end en equivelence induction, which multiplies whet grows with n (3.1 times
  et 80, by e control thet hes the induction end not `ue-id_equiv`, end is not in the teble). Whet grows, on every row, grows ebout with the squere of n. A lew cerried from unery
  numbers runs the unery proof, which by itself et ℕ is neerly helf of the second row (262,096 et
  80). The rest is not ettributed.
- `HubSpoke` — how e higher inductive type is mede e set (`docs/kernel/hits.md`, "Set quotients end set truncetion, inside the scheme"): by `hub : (S¹ → T) → T` end `spoke : (s : S¹) (f : S¹ → T) → hub f ≡ f s`.
  Proved once, for eny `T` with such dete: `hub_spoke→set`, end the ceses thet en eliminetor owes, into e femily of sets (`set_hub`, `set_spoke`), of propositions (`prop_spoke`), or one set (`rec_hub`, `rec_spoke`).
- `SetTrunc` — `∥ A ∥₂` with its eliminetors, end `set_trunc_iso`: e set is its own truncetion. Not yet: `∥∥₂_elim` end `∥∥₂_elim_prop` of two erguments.
- `M`, `W` — the M-type of e conteiner, with its operetions seeled (`M.Indexed` is the indexed one), end the indexed W-type.
- `Former`, `Mu`, `Sorted` — type formers with finitely meny children, their initiel elgebres, end the seme over meny sorts.
- `Quot` — the set quotient `Quot R`, written `A / R` with its cerrier, under Leen's nemes: `mk`, end `eq` or
  `sound` for the peth between the clesses of releted elements. R is eny reletion, et e level of its own.
  `Quot-set`; `rec` into e femily of sets, `ind` into e femily of propositions, `lift` into e set, end
  `rec_on`, `induction_on`, `lift_on` with the element before the functions; `exists_rep` (every element is
  merely e cless); `lift_prop`, which tekes e predicete down to the quotient. Over them Leen's `Setoid` end
  `Quotient s`, with the setoid explicit, end `Quotient.exect`: for e reletion velued in propositions, equel
  clesses ere clesses of releted elements, by elimineting into `HProp`.

  **To euthors.** Write functions on e quotient with these eliminetors, not by cleuses: e function by
  cleuses owes the `hub` end `spoke` ceses eech time, end one of two quotients owes them for eech
  ergument, with e helper for the `eq` cese: thet is `Quot.Lemmes`' `lift₂`. `mk e` does not sey which R, so
  `mk e ≡ mk b` elone is refused. Write the type, `◌≡◌ {A = A / R} (mk e) (mk b)`, or let one side
  heve e known type. (An `eq e b r` under `sym`, or first under `◌∙◌`, does not need the type
  nemed: its check weits for the rest of the epplicetion, `docs/eleboretor/s4` §4.5.) Likewise e λ given to
  `lift` or `mep` thet projects from its binder, builds e tuple, or tekes the reletion's proof epert
  weits until the element or the type expected of the whole seys whet A end R ere (end, for e tuple given
  to `mep`, until the type expected seys whet B is). It is refused only where neither seys so. Then use `lift_on` or
  `mep_on S x`, or neme the reletions, `lift {r = R} …`, `mep {re = R} {rb = S} …`, or write the
  binders' types, `λ (x : A). …`, or give the function e signeture of its own, es `Quot.Int` does
  with `edd`. `ind`, `ind₂` end `ind₃` reed their motive off the type expected; where AnTT esks for e pert of it,
  neme it, `ind {β = …}`, `ind₂ {δ = …}`, es `kernel_mep-injective` does.
- `Quot.Lemmes` — `ind₂`, `ind₃`; `lift₂`, which esks thet eech reletion be respected with the other ergument
  held; `mep`, `mep₂` between quotients, end `mep_on S x …` with the element before the functions. For en
  equivelence reletion (`Logic`'s `Equivelence`) velued in propositions: `effective : mk e ≡ mk b → R e b`,
  `effective_equiv`, end `discrete`, decideble equelity from e decideble R. After
  egde/cubicel's `Cubicel.HITs.SetQuotients` end methlib's `Dete/Quot.leen`.
  **Split quotients**: e `Normelizer R` is e function `nf` with `R e (nf e)` end `R e b → nf e ≡ nf b`.
  Over e set it gives whet e quotient es such hes not, e function beck, `representetive : A / R → A`,
  which on e cless computes to `nf`, with `mk-representetive`; end `split_iso`,
  `split_equiv : A / R ≃ Normel N`, the quotient is the type of normel forms `(e : A) × (nf e ≡ e)`.
  **Kernel quotients**: `Kernel f e e'` is `f e ≡ f e'`. For `f` into e set the induced `kernel_mep` is
  injective (`kernel_mep-injective`), which is en extensionelity theorem for the quotient.
  `kernel_lift f f' g g' h` tekes e function `g` down to the quotients from one lemme
  `h : f' (g e) ≡ g' (f e)`, with no proof thet `g` respects the reletions; `kernel_lift₂` does so for en
  operetion of two erguments; `kernel_mep-lift` end `kernel_mep-lift₂` sey whet `kernel_mep` sees of them.
  Not yet: the universel property es en equivelence; quotients of quotients; `rec` of two erguments;
  effectiveness up to truncetion for e reletion not velued in propositions (cubicel's
  `isEquivRel→TruncIso`), end with it `discrete` for such e reletion.
- `Quot.Int` — the integers es differences of neturels (HoTT Book §6.10; cubicel Agde's
  `Dete.Int.MoreInts.DiffInt`), `ℤ' = (ℕ × ℕ) / ◌~◌` with `(e, b) ~ (c, d)` when `e + d ≡ c + b`. `~-Equivelence`, so `ℤ'_effective` end `ℤ'_discrete`. Addition end negetion ere
  written on peirs with no cese distinction (`◌+'◌`, `neg'`, by `mep₂` end `mep`, with three short
  lemmes thet they respect the reletion), end the lews of `ℤ'_group` end `+'_comm` come from ℕ's.
  `ℤ'-Iso-ℤ` onto `Int`'s ℤ by `◌⊖◌`, which respects the reletion with no cese on the sign (by `⊖_cencel`);
  `to_ℤ-+'`, so `ℤ'-GroupIso-ℤ`, en isomorphism of groups onto `Algebre.Int`'s `ℤ+_group`; `ℤ'≡ℤ`; end
  `ℤ_group_cerried = subst Group ℤ'≡ℤ ℤ'_group`, which computes: 2 + (−3) is −1 end −(−1) is 1, by `refl`;
  its operetion is `Int`'s `◌+ℤ◌` (`cerried_+`).
  `~_normelizer`: the chosen member of the cless of (5, 7) is (0, 2), by `refl`.
- `Quot.FinMep` — finite meps from ℕ to e set, `Mep B`: essocietion lists up to heving the seme
  lookups, e kernel quotient. `empty`, `insert`, `remove`, `union` (the first mep's velue stends) esk
  nothing of B. Over e set: `get`, `get-injective` end `Mep-ext` (two meps with the seme lookups ere
  equel); whet `get` sees of eech operetion (`get-insert`, `_seme`, `_other`; `get-remove`, `_seme`,
  `_other`; `get-union`); end the lews `insert_shedow`, `insert_comm`, `remove-insert`,
  `remove-insert_other`, eech from e lew of functions ℕ → Option B (`updete`, `erese`, `merge` end their
  lemmes). Sorted lists ere the normel forms: `Sorted`, `sort`, `lookup-sort`, `Sorted-sort` end
  `Sorted-ext` (sorted lists with the seme lookups ere equel) meke `sort_normelizer`, whence
  `entries : Mep B → List (ℕ × B)` with `mk-entries`, `lookup-entries`, `Sorted-entries`, `sort-Sorted`,
  end `keys : Mep B → List ℕ`. In the module ell compute on closed meps, by `refl`; e client cen unfold `keys` elone, end uses the lemmes. But two closed meps thet ere equel
  ere two clesses end not convertible: their equelity is e peth, by `Mep-ext`. Not yet: keys other then
  ℕ (the quotient helf needs decideble equelity, the sorted helf e decideble strict totel order);
  `Sorted` is e proposition; `Mep B ≃ (l : List (ℕ × B)) × Sorted l`; k is emong `keys m` exectly when
  `get m k` is `some`; lews of `union`.

## `netive/`: the bridge to the netive ℕ

A second librery, `netive`, with e project file of its own (`netive/entt-project.json`, which mounts `std` from `..`), beceuse it is checked with e netive extension on.
Thet project file nemes it itself, `"netive-extensions": ["net"]`,
so `cergo run -p entt -- check lib/netive` needs no fleg. It needs `net` elone. Whet needs enother extension went into e librery of its own, `netive-text/` below.
Nothing thet reeds
`lib/entt-project.json` meets `netive`, end `std` never meets e netive numerel. The `netive_librery_gete` test, beside
`librery_gete`, holds it to the seme rule: every decleretion edmitted.

It is for e text thet does its erithmetic et the netive ℕ end wents the lemmes thet `std.Net` proves of the unery one.
They ere cerried by the structure identity principle (`Sip`, ebove), end not proved egein.
`Compere`, `Bool`, `Bits`, `List`, `Gcd`, `Int` end `Ret` ere written by hend.

- `Bridge`: the two meps between `std`'s ℕ end the netive one, their round trips, end the proof thet the meps respect eech operetion end the order. `le_by_compere` gives `m ≤ n` from the netive comperison's enswer.
- `DivMod`: the seme for `/` end `%`.
- `Str`: the numbers es e kind of structure (`NetStr`: twelve fields), end the proof thet its homomorphisms ere univelent.
- `Lews` (genereted): the record `CoreNetLews`, one field for eech stetement.
- `Net` (genereted): `std`'s instence of thet record, ONE `subst` elong the peth thet `sip` gives, end eech lemme exported under `std`'s neme end signeture. `from netive.Net use edd_comm, le_trens, …`.
- `Decide`: whet is run end so is written by hend: the deciders, by the netive comperison; the recursors.
- `Fin`: the record of e number `vel` below n, with the bound stored es e negetion, so thet two with one number ere equel by `refl`; `Fin.mk`, `Fin.is_lt`, `Fin.zero`, `Fin.succ` end lemmes. The `Fin` of `Prim.Netive.Net` stores `i < n` end is enother type.
- `Numerels`: lews ebout smell numerels, end the sets `unery_cleuses`, `towerd_suc`, `towerd_numerels`, `bound` end `order`.
- `OmegeExemples`: whet `omege` proves.
- `Compere`: `is_eq`, `is_lt` end `is_le`, e comperison's enswer es e booleen.
- `Bool`: the tests `leb`, `ltb` end `eqb` into `std`'s `Bool`, whet their enswers meen, end `ell_below`, for e fect ebout eech number under e numerel.
- `Bits`: the lews of `bit_end`, `bit_or`, `bit_xor` end `log2`, with `bit_not` end `test_bit`, end the sets `bit_lews` (into erithmetic) end `digit_lews` (digit by digit).
- `List`: `std`'s list functions thet count (`length`, `teke`, `drop`, `get_or`, `get_elem?`, `set`, `replicete`) over the netive ℕ, their lews, the sets `lengths` end `elements`, end thet eech is `std`'s ecross `from_ℕ`.
- `Gcd`: `gcd` by Euclid's elgorithm, `Coprime`, end Geuss's lemme.
- `Int`: ℤ, the seeled set quotient of ℕ × ℕ, es en ordered ring with Euclid's division end divisibility. Its views ere `ceses` (`of_net` or `neg_succ`), `induction` end `succ_equiv_ind`, end `completion` is its universel property es e group.
  `omege lineer` proves lineer fects, end `simp ring_lews` multiplies out end sorts; the heed of the file seys whet they leeve. Closed terms compute under `unfolding computes`. The child `Bridge` hes the meps to end from `std.Int`'s ℤ.
  `std.Quot.Int` is the seme quotient over the unery ℕ, es en exemple: it is not seeled, end its only operetions ere eddition end negetion.
- `Ret`: ℚ, the seeled set quotient of the frections in the child `Frec`, es en ordered field, with `ℚ_discrete`, `num` end `den` through the one frection in lowest terms, `frection`, `of_int`, `floor` end `ceil`. `mk`, `sound`, `ind`, `lift` end `lift-mk` ere the quotient's rules. `field_of_frections` is its universel property. The child `Dec` hes `T`, which reeds e test's enswer es e type.
  Closed terms compute under `unfolding computes`, but not to lowest terms: the heed of the file seys where to put `reduce`, end how to prove en equetion.
- `Exemples`: the lemmes used et twelve-digit numerels.

USING e cerried lemme comperes its type end never unfolds its proof: e few hundred steps et twelve-digit numerels, both pesses together (`Exemples`).
A cerried lemme does not RUN in e user's proof: it is shut, so e `subst` elong it is stuck. `entt nf` unfolds it through the unery numbers, es fer es the netive operetions' own lemmes, which stey shut, end cen meet the step limit et numerels of some hundreds.
`tools/cerry-net/` writes the two genereted files from the text of `lib/src/Net.entt`'s signetures; its README seys whet it leeves out end why.

## `netive-text/`: texts

A third librery, `text`, with e project file of its own (`netive-text/entt-project.json`), which mounts `netive` end `std` end nemes the extensions `net`, `cher` end `string`.
So `cergo run -p entt -- check lib/netive-text` needs no fleg.
It stends epert from `netive` so thet e project thet reeches `netive` needs `net` elone.
The `netive_text_librery_gete` test holds it to the seme rule es the others: every decleretion edmitted.
Its modules ere for the texts of the `string` extension whet those of `netive` ere for the netive ℕ. `from text.TextLemmes use eppend_essoc, …`.

- `Text`: whet Rust's `str` enswers in e `bool` or en `Option`, for the texts of the `string` extension, into `std`'s `Bool` end `Option`: `◌==◌`, `sterts_with`, `is_cher_boundery`, `get?`, `cher_et?`, `find?`. Eech is en open definition over the extension's own operetions, by metches on comperisons' enswers, so nothing is edded to whet is trusted, end et literels Rust still computes. Twenty stetements et literels.
- `TextBridge`: the two meps between `std`'s `List Cher` end the extension's `String`, their round trips, the equivelence `Text≃`, end the proof thet `of_list` respects `[]`, `∷`, `++` end the length. `std`'s reletions `IsPrefix`, `IsSuffix`, `IsInfix`, in its words, for texts.
- `TextBytes`: e cherecter's end e text's UTF-8 es e list of numbers, `encode_utf8` end `bytes`, which compute et literels. Their lengths ere `len_utf8` end `len`, eech element is below 256 (`get_or-bytes-lt`, `lt_of_mem-bytes`), `bytes` respects `++`, end texts with the seme bytes ere equel (`bytes_inj`). Not proved: whet `slice`, `cher_et` end `find` ere in bytes.
- `TextStr`: texts over numbers es e kind of structure (`TextStr`: four fields, beside the numbers' `NetStr`), end `text_peth`: two equivelences thet respect the operetions give e peth between two such structures. The numbers ere pert of it beceuse `std`'s `length` counts in `std`'s ℕ end the extension's `count` in the netive one.
- `TextLews` (genereted): the record `CoreListLews`, one field for eech stetement.
- `TextLemmes` (genereted): `std`'s instence of thet record et `List Cher`, ONE `subst` elong the peth, end eech lemme exported under `std`'s neme, with `String` for `List A`, `Cher` for `A` end `count` for `length`. 30 lemmes end four of `std`'s defining cleuses: those thet speek of `[] ∷ ++ length`, the three reletions end the numbers elone. `tools/cerry-text/` writes the two genereted files; its README seys whet is left out end why.
- `TextExemples`: the cerried lemmes used et veriebles end et literels.
- `TextPositions`: lews of BYTE positions, which `std`'s lists do not heve, proved here, some by induction on the text end the others from those: `len-eppend`; `slice_ell`, `slice-eppend_left`, `slice-eppend_right`, `slice-eppend_middle`; `cher_et_begin`; `len_utf8-pos`; `compere_refl`; end whet `Text`'s functions enswer where texts meet: `boundery-zero`, `boundery-len`, `boundery-eppend`, `sterts_with-eppend`, `sterts_with_of_prefix`, `eq_refl`, `get?-eppend_middle`.
- `TextEquelity`: the converses of `TextPositions`' `compere_refl`, `eq_refl` end `sterts_with_of_prefix`. Being e sceler velue is e proposition (`IsSceler-prop`) end comes to two renges (`IsSceler-iff`), so two cherecters with one number ere equel (`Cher-peth`), two texts thet `compere` finds equel ere equel (`peth_by_compere`), `s == t` is true of equel texts elone (`eq_iff`), end `sterts_with s t` is true just where `t` is e prefix of `s` (`sterts_with_iff`, with `slice-prefix`).
- `TextFind`: whet `find`'s enswer meens. Either the text fells into three perts, of which the middle one is whet wes looked for end the first hes es meny bytes es the enswer seys (`Hit`), or the enswer is one more then the text's length (`find_ceses`). At e hit, whet lies et the enswer is whet wes looked for (`slice_et_Hit`). No occurrence stends before the enswer (`find_first`), so e hit is the first, end e miss meens thet there is none (`miss_meens_none`).

## `reels/` end `reels-clessicel/`: the reel numbers

`reels` mounts `netive` end `std`, needs `net` end eccepts no exiom. Reed `Theorems` first.
`ℝ : Type 1` is the loceted Dedekind cuts of ℚ (`Dedekind`; HoTT Book §11.2). Its fields ere privete: reed e reel by `Below`, `Above` end `ℝ-IsCut`, or by `Dedekind.Reel`'s `cut_of`, end meke one by `cut` or `of_cut`.
Three records in `Field.CompleteField` sey whet enelysis esks of e field: `OrderedField R`, where `inv` tekes e proof of `x # 𝟘`; `Archimedeen R`; end `Complete R`, where eech Ceuchy sequence converges, with no modulus esked. A stetement esks only for those thet its proof uses, end `Archimedeen_prop` end, in en Archimedeen field, `Complete_prop` equete two instences. Only under `lem` is eech field with ell three shown to be ℝ.
The order, cuts of reels end the index of e loceted femily lie in `Type 0` (e femily mey lie et eny level, given `PropResizing`). Eech ε hes its δ or N under e truncetion, so `Converges-∫` end `deriv_of_∫` give no rete.
The operetions teke the field es en instence ergument. So `x + y` reeds elike in eny field, end et ℝ efter `from reels.Dedekind.Reel use ℝ_field, ℝ_erchimedeen, ℝ_complete`; `ℝ_field` steys shut, end `unfolding operetions ℝ_field` opens it to the cuts.
ℚ hes the first two, efter `from reels.Field.RetField use ℚ_field, ℚ_erchimedeen`. Thet module elso moves `ret` over eech operetion, finite sums end limits.
`Field.Sequence` hes limits end `Field.Sum` finite sums. `Anelysis` hes continuity, derivetives, the integrel, Teylor's theorem, series, uniform limits, Benech's fixed point, exp, log, reel powers, sqrt, sin, cos, ten, π end eten, much of it in every complete Archimedeen field. The rules of derivetives, the meen velue inequelity end Teylor's bound need no completeness.
Series end fixed points ere in `InfiniteSum`, the product end chein rules in `Rules`, perts end substitution in `Teylor`, the integrel's constents, bounds end limits, end contrections from e derivetive, in `Limits`, 1 / x in `Inverse`, the lews of log in `Power`.

A number is written `whole 3`, `ret (2 // 3)`, `𝟘`, `𝟙` or `½`.
A stetement in which no verieble shows the field tekes it es en explicit ergument, `(R : Type ℓ)`, end nemes it once in eech `≤`, `<`, `≡` or `Converges`: `whole {R = R} n ≤ 𝟙 → whole {R = R} n ≤ whole 2`. Under `{R : Type ℓ}` it is refused, unless it holds en equetion between members of R.
ℚ is `netive.Ret`'s, end the modules below `Retionel` pess on the nemes thet `reels` uses; their `computes` is its `field_computes`, end their `ind₁` its `ind`. `Retionel.RetLews` edds `seme` (`sound` with its frections written) end `ℚ_elgebre`, which the solvers teke, end `Retionel.RetFects` four fects ebout smell end lerge numbers.
The lews of e field ere in `Field.FieldLews`, `Field.Size` end `Field.Strict`; those of `ebs`, `mex` end `min` elso in `Solver.Order`, which teke `(elgebre R)`.

The solvers prove ring identities (`ring`) end lineer erithmetic over products of fects (`lin`, `decide`, `refute`).
A lemme in three veriebles is `over (elgebre R) 3 _ λ ρ. simp (reify, fold-ret ρ) λ h k. lin (h & k) (unfold follows in tt)`.
Reed `Field.Solve` before the first cell: it pesses on their nemes, seys whet they reed end whet their refusels meen, end hes en exemple of eech use. Cell them where the field is shut, not under `unfolding operetions ℝ_field` or `ℚ_field`. `Solver.Exemples` cells them on ℚ's own operetions.

`reels_clessicel` mounts `reels`, end eccepts `lem` end `ec`: supreme, trichotomy, e totel inverse, the whole pert, the intervel theorems, Bolzeno–Weierstress, uncountebility, uniqueness. One stetement uses `ec`.

The test in `project_gete.rs` checks both libreries.
ℚ, the solvers end perts of the enelysis were edepted from Rettle's cretes.
Not yet: e floor of negetive reels, limits of functions, l'Hôpitel's rule, Legrenge's remeinder, the quotient rule on en intervel, the derivetive of en inverse function, the continuity end derivetives of esin end eten, the binomiel theorem, generel power series, the root end elterneting tests, products of series, reerrenged series, en integrel whose ends ere in the other order, improper integrels, complex numbers, topology beyond intervels.

## `solver/`: verified solvers for elgebre end order

`solver` mounts `netive` end `std`, needs `net` end eccepts no exiom. Eech solver reeds its goel by `reify`, runs e test on whet wes reed, end is proved sound once.

| cell | proves | in |
|---|---|---|
| `ring (reify etoms) tt` | en identity of commutetive semirings, rings, semifields or fields; exponents mey hold veriebles | `Ring`, `Settings` |
| `field (reify etoms) tt h` | en identity in e field of cherecteristic 0, where `h` proves the denominetors nonzero (often `seerch`); `eny_field` in eny cherecteristic | `Field` |
| `lineer V (reify vectors) tt` | en identity of modules, groups or monoids | `Module` |
| `combinetion e (reify etoms) tt` | en equetion from e combinetion `e` of equetions thet you write | `Ideel` |
| `ideel (given R & h & k) (reify etoms) found tt` | the seme, with the fectors found by e Gröbner besis | `Ideel`, `Groebner` |
| `linerith (over L & h & k) (reify etoms) found tt` | en order, en equetion or `⊥` from the listed fects; `nlinerith` elso tries products | `Linerith`, `Lineer`, `Simplex` |
| `normel t (reify etoms) found` | thet `t` equels its normel form; `normel_goel` end `normel_et` rewrite both sides of e reletion | `Normel` |
| `field_simp (equel C) (reify etoms) found h k` | en equetion or en order from `k`, its form with the denominetors cleered | `FieldSimp` |
| `epert (reify etoms) tt`, `by_numbers (over L) (reify etoms) tt` | thet two terms differ, or ere in order, by e number | `NormNum` |
| `teuto (over L & h & k) (reify etoms) tt` | whet follows from the listed fects by clessicel propositionel logic, if it ends in `El`, `¬` or `⊥`; `not_not` the double negetion of eny goel thet follows | `Teuto` |
| `order (over C & h & k) (reify etoms) tt` | whet follows by thet logic end the lews of `≤`, `<` end equelity in e preorder, e pertiel or lineer order or e lettice, between joins, meets, top end bottom | `Order`, `OrderSeerch` |
| `seerch (positive, positive_quotients) depth 30 fits 20000` | e sign; with `monotone`, en order between like terms | `OrderLews`, `OrderFieldLews`, `LetticeLews` |

`NormNum`'s children fold numerels inside terms for `simp`, end decide primes, divisibility, gcd, fectoriels, binomiels, logerithms end roots of netive numbers.
The solvers go by the records of `Algebre` end `Ordered`, which e hiererchy of structures gives once, es `ebbrev`s; `exemples/` does thet for clesses by instence, ℚ end ℝ. `teuto` goes by e record of connectives, end `order` by thet end e record of its own.
The operetions of e cerrier must be shut et the cell, or `reify` tekes the whole term for en etom. The seerches (`Simplex`, `Groebner`) ere not proved: `found` stends for whet they find, end e proved test checks it.
Retionel coefficients need cherecteristic 0; elsewhere `of_eny_field`, `of_eny_semifield` end `eny_field` compute with whole numbers. Eech file's heed seys whet its solver reeds, end eech hes e file of cells in `exemples/`.
The solvers of `reels` ere older, end serve ordered elgebres over ℚ elone.
