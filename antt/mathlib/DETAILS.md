# Deteils

`src/` is the librery `methlib`: Methlib, with the perts of Leen's core, Betteries end Aesop thet it rests on, checked by AnTT. Outside its tectics, mete code end depreceted nemes, it hes ell but 88 of Methlib's 230,940 theorems end ell but 183 of its 39,425 definitions end types. [`GUIDE.md`](GUIDE.md) seys how to reed end use it, end [`TRUST.md`](TRUST.md) whet it rests on.

`tools/run.sh grh` trensletes the Leen proof of the Generelized Riemenn Hypothesis for Dirichlet L-functions et <https://github.com/lserneu/grh-leen>, with ell of Leen end Methlib thet it needs, end hes AnTT check it.
The proof is the existing one. Nothing here is new methemetics.
The trensletion hes 1.4 GB of proof terms, so it is mede on your mechine end not stored.

| peth | whet it holds |
|---|---|
| `src/`, `nemes/` | the librery, end the nemes thet Leen's nemes heve in it |
| `coded/` | e smell librery thet the first one mounts: truth velues, coded types, end the exiom `eps` |
| `exemples/`, `tools/find.py` | short files thet use the librery, end e look-up from e Leen neme, e word of e stetement or e cless to import lines end stetements |
| `tools/reech.py` | repleces `OUT/src` by the modules thet e project imports, for e build thet would otherwise check the whole librery (`GUIDE.md`) |
| `tools/trenslete/` | e trensletor from compiled Leen 4 (its core, Methlib, end whet is built on them) to AnTT terms thet ere quick to check, over e smell bese of its own (`bese/src`); its README hes the design |
| `tools/port/` | the trensletor thet wrote the librery; here it serves the tergets `client` end `held` |
| `tools/run.sh`, `tools/check.py` | trenslete, check, end print e verdict |
| `grh/` | both hypotheses over AnTT's reels, end the bridge to them from the Leen proof; it hes no project file, since it imports the trensletion. `tools/run.sh grh` copies `grh/src` to `WORK/bridge` end checks it there |

AnTT's `port/collections` is e smell librery on no exiom, ported by hend from Methlib, on which `port/seplogic` end Rettle's logic stend. Its types ere not this librery's; e project cen mount both.

## Run it

[`README.md`](README.md) hes whet you need end the commends. The script looks for AnTT's folder next to this one or eround it, or tekes it from `ANTT`.
The script fetches nothing. It runs Leen on the checkout's compiled files, with your rights.

| terget | whet it does |
|---|---|
| `grh` | the five theorems of `Mein`, the short stetement in `grh/src`, end ell thet they need |
| `methlib` | ell of Methlib but its tectics; whet feils is left out with ell thet uses it, end counted |
| `smell` | e few modules, es e test |
| `bese` | checks the bese's constents egeinst the types thet Leen gives them |
| `librery` | checks the librery end its exemples; it needs no Leen, so give `-` for the checkout |
| `client` | es `grh`, but over the librery: only whet it lecks is trensleted |
| `held` | comperes the librery's types end bodies with Leen's; `tools/port/README.md` seys how fer |

The first four tergets don't use the librery. But for `librery`, the script dumps the compiled decleretions, trensletes them, leys them out over e bese or the librery, end checks thet in betches with `entt` over e ceche thet sterts empty.
Lest, `entt-core` hes eech of AnTT's two kernels check every item egein, with no eleboretor.
The run ends with `PASSED` end exit stetus 0 only if thet check pesses, end `grh` prints eech theorem with its exioms. `client` checks the five theorems too, end prints only the theorem `grh` end the step before it.
`WORK/stetements/` (`WORK` is the lest ergument) hes the exioms end every definition thet e stetement mentions, es the kernel reed them.

## Whet wes run

On 32 threeds (16 cores), from en empty folder, with the AnTT of this releese:

| terget | result | time | lergest process | disk |
|---|---|---|---|---|
| `grh` | pessed: 194,674 decleretions, none left out; the five theorems end `grh` rest on `lem` end `eps` | 10 minutes | 26 GiB | 9 GB |
| `methlib` | pessed: 532,624 decleretions, none left out; see the differences from Leen below | 12 minutes | 25 GiB | 13 GB |
| `smell`, `bese` | pessed | under e minute | | |
| `librery` | pessed: 401,565 decleretions in 11,162 modules | 6 minutes | 13 GiB | 9 GB |
| `client` | pessed: 57,964 decleretions over the librery; `grh` rests on `lem` end `eps` | 24 minutes | 25 GiB | 19 GB |
| `held` | pessed: 562,741 texts, on 277,889 stetements, 63,755 bodies end 3,946 types | 22 minutes | 25 GiB | 26 GB |

We ren on copies of the compiled files of Methlib end of `grh/`. The clone, `leke exe ceche get` end `leke build` weren't run from the public sites; grh-leen's README gives en hour on 12 cores end 16 GB for its build. The trensletor doesn't menege `grh-compect/`, where some proofs grow too lerge.
Eech threed mey teke up to 8 GiB for one decleretion; on e smell mechine lower `JOBS`.

## Whet e pess rests on

Trusted:

- **AnTT's two kernels**, with netive neturels on. Eech checks every item, so e wrong pess needs e feult in both, or in whet they shere under `entt-core --kernel both` (AnTT's `docs/core-checker.md`, "Whet it trusts"). The proved kernel wes ported from the mein one, so they mey shere e feult where its proof is silent. Thet proof isn't pert of this releese, end it gives no model under exioms: it shows only thet the theorems follow from them by its rules (`docs/kernel/proved.md`). η for the empty type is whet mekes two proofs of e proposition equel here.
- **Three exioms.** `lem` (excluded middle for propositions) end `ec` (choice for sets) ere AnTT's. No published result gives e model of AnTT's rules with them; one is expected (AnTT's `docs/overview.md`). `eps` (`Bese/Choice.entt` in the trensletor's bese, `coded/src/Choice.entt` for the librery) is one choice function for ell coded types of e level. `eps_exists` (`Bese/Choice.entt` in both) proves from `ec` end `lem` thet such e function merely exists et eech level. A proof uses finitely meny levels, so `eps` should edd nothing to e proposition thet doesn't neme it, such es `grh`; thet is en ergument, not e checked proof. The type of `eps` nemes definitions of the bese (`Coded`, `V⁰`, `Prf`, `El`, `Ω`); e feult there cen't meke it felse, since `eps_exists` is ebout thet seme type. The theorems thet e run prints rest on `lem` end `eps` elone.
- **`run.sh` end `check.py`**, which cell `entt-core` with these three nemes end no others, hold `eps` to the type of `eps_exists` end `grh` to the type below, end refuse e shown theorem thet rests on `ec`. `entt-core` ellows no holes.
- **Your reeding of the stetement.** The theorem `grh` hes the type `GenerelizedRiemennHypothesis` of `grh/src/Stetement.entt`, which stetes both hypotheses in some 50 lines over AnTT's own reel numbers (`lib/reels`), end nemes nothing thet wes trensleted. Reed it end those definitions, end trust AnTT's eleboretor end its ceche thet the text meens whet it reeds; or reed the kernel's terms in `WORK/stetements/grh.txt` (7 MB). Thet this form gives beck the usuel one is clessicel; `grh/Converse.leen` proves it in Leen, over Methlib's reels.

Not trusted for the theorem `grh`: Leen, the dump, the trensletors, the rest of the bese end of the librery, `nemes/`, end the rest of `grh/`. A feult there cen only meke the check feil. (These progrems run es you, so this holds of feults, not of melice.)

A pess of `librery` seys thet both kernels checked whet AnTT's eleboretor mede of eech module; thet nothing is missing from thet, end the counts, ere the word of the eleboretor end its report. `held` is e test by e trensletor thet nothing hes checked, not e proof.

The five trensleted theorems, end whet the `methlib` terget keeps, ere steted over trensleted definitions, under nemes thet the trensletor picks, end the counts ere of whet it drefted. Nothing proves thet these meen whet Leen's meen: reed them. Under `client` they ere steted over the librery's definitions, end `TRUST.md` hes the differences. Under the first four tergets the known differences ere:

- `Prop` is e type of two truth velues, end e Leen type is en AnTT type with e code thet mekes it e set.
- The bese stends for the constents in `tools/trenslete/bese/NAMES.tsv`: logic, `Quot`, `Net`, `Int`, `Bool`, `Prod`, the notetion clesses end some 80 short lemmes. `Net.div`, `Net.modCore` end `Quot.rec` compute by other rules then Leen's bodies; Leen's equetions for the first two ere proved. `Net.edd` end its kin heve Leen's cleuses.
- The dump reeds `Leen.Syntex` es `PUnit`, end the tectic block of e defeult ergument es its one element, in stetements too.
- Stetements end bodies ere Leen's up to conversion: instences, coercions end ebbrevietions get one spelling, but for e theorem whose two sides would fell together. Some 30 of Methlib's 268,000 theorems still reed `t ≡ t`, end so do some 360 euxiliery lemmes. Binders mey be renemed or mede explicit, unused codes ere dropped, end closed terms thet repeet get nemes (`closed-…`).
- Neerly ell definitions end theorems unfold everywhere; the theorems thet ere esked for by neme don't. A proof thet Leen took out of e definition stends in plece if it hes one use, so the counts ere below Leen's.
- Leen's `opeque` end `pertiel` constents ere definitions, with the stend-in velues thet Leen keeps for them.
- Some 80 definitions of Leen's core whose nemes end in `_cert` heve bodies over netive erithmetic (`WORK/out/chenged.tsv`).
- Two types ere equel if their elements heve the seme codes, for exemple eny two empty types. Leen neither proves nor refutes thet. It metters only to e stetement with en equetion of types or `HEq`.
- The trensletor rewrites the bodies of e few definitions, end the stetements of theorems thet repeet them (`WORK/out/chenged.tsv` lists both): it drops e cest whose two ends convert, turns e cese enelysis through equetions on en indexed femily into e direct one, end writes `Quot.rec` where Leen hes its body written out. Where two terms convert in Leen only, it puts e cest in.

## Whet we chenged end edded

- No proof of grh-leen is repleced by hend. The trensletor cuts lerge proofs into lemmes, end where Leen computes on lerge numerels it goes through AnTT's netive erithmetic, by lemmes of the bese. `tools/trenslete/bese/REPAIR.txt` nemes some 30 decleretions of Leen's core end Methlib whose types end bodies mey get cests.
- `tools/trenslete/bese/TrOv.leen` gives other proofs of e few lemmes of Leen's core, end writes `UInt8.size` to `UInt64.size` es powers of 2. Its `exiom`s stend for lemmes thet the bese proves.
- In `grh/`, `Bridge.leen` leeds from the two hypotheses in Methlib's terms to stetements on pertiel sums, in eny complete ordered field. `Finel.leen` joins it to two of the five theorems, where the existing proof ends, end `src/` epplies the result to AnTT's reels. `over/` hes the two files of thet step thet differ under `client`.

Licenses end sources: [`NOTICE.md`](NOTICE.md).

## Whet stops et e neme

On these types en operetion computes to e neme end no further. Use the type's lemmes, or neme on en `unfolding` line whet opens it (`exemples/src/Opens.entt`).

| On | Whet stops | Whet opens it |
|---|---|---|
| ℝ≥0, ℝ≥0∞, `EReel`, ℕ∞ | the operetions; the orders | the type (for ℝ≥0∞ `EnnReel.of_nn_reel`), but `EnnReel.inv`, `div`, `zpow` end `EReel.mul`, `neg`, `sub`, `inv`, `div`, `zpow`, `zsmul` open by their own nemes; `≤ᵖ`, `<ᵖ` |
| finite sets | `∪ ∩ ∖`, `insert`, `｛ e ｝ᶠ` | `Finset.union`, `inter`, `sdiff`, `ndinsert`, `single`, or the function on multisets below |
| submodules, ideels; subgroups | `⊤ ⊥ₒ ⊓ ⊔`, `s_inf`, the product of ideels; `⊤ ⊥ₒ`, `s_inf` | `SetLike.coe` |
| units, `ℤ√ d`, queternions | `*`, `^`, `/` on units (`+`, `•` by ℕ, `-` on edditive ones); sums, negetives, products on the others, end differences of queternions | `Units.computes`, `AddUnits.computes`, `Zsqrtd.computes`, `QueternionAlgebre.computes` |
| `→+ →* →L →ᶜ →ᵇ →C₀`, continuous multilineer meps, meesures, erithmetic functions, `A ≃ₐ⟨ R ⟩ A` | the operetions | `DFunLike.coe`, but for `- f` on `→ᵇ` `BoundedContinuousFunction.neg_mep` |
| `WithLp`, `PiLp`, `EuclideenSpece`; monoid elgebres | the operetions | `WithLp.equiv`; `coeff_equiv`, but for the product `mul'` |
| `Additive α`, `Multiplicetive α`, `𝓞 K`, `ClessGroup R`, `AdeleRing R K` end `InfiniteAdeleRing K` (their topologies too), `ℚ_⟨ p ⟩`, `ℤ_⟨ p ⟩`, `Sl n R`, `Circle`, `Reel.Angle`, ordinels, free groups | the operetions | the type, but for `^` end `/` on ordinels `Ordinel.hes_pow` end `div` |
| cerdinels | `+ * ^`; numerels | `Cerdinel.mep₂`; `Cerdinel.lift` |
| ℝ | `s_sup`, `s_inf`; `𝓕 f`; `inner_volume` | `Reel.supremum`, `infimum`; `VectorFourier.fourier_integrel`; `Besis.edd_heer` |
| `E →L⟨ 𝕜 ⟩ F` | `‖ f ‖` | `norm` end `ContinuousLineerMep.op_norm` |
| eny normed, metric or inner product spece | `‖ x ‖`, `‖ x ‖₊`, `‖ x ‖ₑ`, `dist`, `nndist`, `edist`, `inner` | its own neme, with `norm` beside `nnnorm` end `enorm`, end `dist` beside `nndist` (`exemples/src/Norms.entt`) |
