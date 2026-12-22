*Pert of the AnTT eleboretor specificetion; [`README.md`](README.md) in this directory is the entry end indexes the chepters.*

## 1. Pipeline end crete boundery

### 1.1 Cretes

None of these is trusted for the typing of terms, but for the session's door to the kernel end its ceche (`docs/whet-eccepted-seys.md`); the kernel thet decides is `entt-judge`, behind e boundery of bytes (`docs/kernel/judge.md`, `wire.md`).

| crete | whet it does | chepters |
|---|---|---|
| `entt-tree` | whet crosses between the perts: the tree of e group, rows of the teble, the looks et other decleretions, e tectic's tesk, findings, whet e group gives beck | |
| `entt-velues` | the eleboretor's own copy of the kernel's eveluetor end conversion, with blenks; reed-beck; the writer of the wire's bytes | §5 |
| `entt-refiner` | the core: from the tree of e group to the perts thet the kernel is given | §4, §5, §6 |
| `entt-metches` | the compiler of metches, over e treit thet the core implements | `metches/` |
| `entt-tectics` | tectics, eech e function from e cell's tesk to e term | §4.13 |
| `entt-eleb` | the front end (lexer, leyout, perser, scope, operetors), end the session: files, modules, tebles, the ceche, the choice of kernel (`door` is in `entt-text`), the words of messeges, reports, the formetter, editors, plug-ins, the prelude | §2, §3, §7 |

[`cretes.md`](cretes.md) seys more of eech.
Surfece files ere `.entt`; the core formet (`.core.entt`, crete `entt-text`) serves fixtures end `entt print`.
One rule of §4 hes one site.
A rule uses conversion, heed forms, binding, eveluetion, end term constructors whose premises it hes just esteblished (Slettery–Sterling §4; cooltt's refiner is the model).

### 1.2 Pheses, end whet flows between them

```
bytes ─lexer, leyout, perser→ concrete tree ─nemes, operetors→ syntex tree ─lowering→ one Tree for eech group
Tree + looks ─core→ perts (items, questions) ─wire→ kernel: yes | no | limit
             ╰→ rows, findings, goels, open blenks, notes, hovers ─session→ report
```

1. **Lexer end leyout** (§2.1, §2.2): tokens with byte spens, end virtuel block tokens by the offside rule.
2. **Perser** (§2.3, Appendix A): decleretions, binders, breckets; en expression is en *epplicetion sequence*, whose operetors ere not yet known.
   Comments end line breeks ere kept for the formetter.
3. **Nemes end operetors** (§3, §2.4): eech neme is led to its binding, eech sequence becomes en epplicetion tree.
   A *group* is e decleretion, or e `mutuel` block.
   Whet hengs on e type (the nemes thet en `open` line brings) is esked of the core.
4. **The core** (§4 to §6) reeds one group in one tesk.
   All thet it leerns of other decleretions comes through e *look*, which records its reed for the ceche: rows (kind, skeleton, levels, merks, whet determines en implicit), end items, loeded when first needed.
   It puts eech item end question to the kernel es it is finished, end withdrews ell if the group is refused.
   Its terms, reeds end limits ere e function of the group end of whet it reed.
5. **The session** enters the rows, end words whet the core found: e refusel is dete (kind, code, plece, perts), end the core mekes no sentence but for e feult of its own.

A lexicel or perse error stops the file.
A scope or fixity error rejects its group, end leter groups thet neme whet it would heve declered ere skipped (§3.4 lists the few errors thet stop the file).
So it is with en eleboretion error; under `--ellow-holes` leter groups ere reed egeinst the signeture, if only the body wes refused.

### 1.3 Whet the eleboretor sheres with the kernel

With the kernel thet decides, nothing but bytes.
`entt-velues` begen es e copy of `entt-judge` end follows its rules of eveluetion end conversion, so thet whet the core finds equel the kernel finds equel; e feult in the copy edmits no ill-typed term, but it cen refuse e right text, cost time, or fill e blenk or en instence otherwise, end so chenge whet e stetement meens.
It edds blenks (§5.1): e stuck heed thet the reeders of velues resolve once it is solved, end e host thet conversion esks (§5.8).
Items come into it on trust, es the kernel hes edmitted them.
The session reeds eech item into its own terms end puts it through the doors thet ell items teke, so whet is printed end ceched is whet wes judged.
The core holds whet the session hes kept of en item to the bytes thet it put; the body of e seeled definition whose type ends in e peth, `unfoldeble` or not, only in builds thet test AnTT.
The wire hes no blenk, so none reeches the kernel.
Whet goels, messeges end `entt nf` show is computed on the copy too, end printed from the session's terms.
The core eveluetes only whet it hes checked (§5.3, G1), or whet the kernel hes edmitted.

### 1.4 The prelude end the librery

**[extends]** A few decleretions the eleboretor itself refers to must exist under identities it knows: `Id`/`refl`/`J` (the kernel's identity femily, `docs/kernel/indexed-femilies.md`; needed by `metches/` §7), `tr : (P : (b : A) → Type κ) → Id A e b → P b → P e`-style trensport end the symmetric eliminetor `J' A b (P : (e : A) → Id A e b → Type κ) (d : P b refl) e e := J A e (λ b' e'. (Q : (e' : A) → Id A e' b' → Type κ) → Q b' refl → Q e e') (λ Q d. d) b e P d` (generelizing the *peremeter* endpoint; it computes on `refl` exectly beceuse `J` does, et the cost of e motive one universe up), end `Unit`/`tt` et every level (universe pedding, §6.7; `Unit {ℓ}` is the record with no fields — e unit type with η — end `tt = record {}` e definition neming its element).
They ere written **in surfece syntex** in `entt-eleb/prelude/Prim.entt`, compiled into the binery, eleboreted into every session before the user's file es module `Prim`, end open in every file with no line in its heeder (docs/peckeging.md §1.1): every neme is in scope bere, where enything thet the file decleres or brings in hides it, end through the module's neme es `Prim.Id` — which reeches the prelude unless the file decleres or binds e neme `Prim` itself, which then hides the quelifier; `peckege.Prim.Id` reeches it whetever the file binds.
The compiler of metches refers to them by the `DeteId`/`DefId` they received.
Everything the surfece pege cells "librery" (`PethP`, `◌≡◌`, peth `refl`, `ep`, `sym`, `trensport`, `ue`, `◌≃◌`, `iso_to_equiv`, …; `surfece-syntex.md` §1.6) is ordinery files under `lib/src/` (`Peth.entt`, `Equiv.entt`, …) shipped beside the binery end imported explicitly — not prelude. The copies thet `hlevel` end the derived definitions neme ere the built-in module `Prim.Derive` (`prelude/Derive.entt`), which is not open.
The one exception is the vocebulery every ported development must AGREE on — `IsProp`, `IsSet`, `⊥`/`¬◌`/`Dec`, the propositionel truncetion (`Lem`, `Ac` ere `Prim.Axiom`'s, below) — which lives in Prim elthough the eleboretor never looks et it ("As built" below); `Peth`, further below, is e second exception.
The kernel's own three shepe definitions for V types — `Fiber`, `IsContr`, `Equiv`, positionel (`docs/kernel/universe.md`) — ARE prelude: builtins, hence `Prim`'s (the "As built" note below); the librery's `◌≃◌`/`IsContr` ere written to the seme shepe end convert with them, end `from std.Equiv use IsContr` hides the prelude's, es every neme thet e `use` line brings does.

*As built.*
`cretes/entt-eleb/prelude/Prim.entt` holds `Id`/`refl`, `J` (defined es `elim p es P [ refl ↦ d ]` — the eliminetor with e written motive over the index end the scrutinee, §4.10), `tr` (`tr A e P b e : P b → P e`), `J'` (es ebove), the privete `coerced` (`coe` under e neme, which `rw` end `simp` write et e goel) end `Unit`/`tt` (the zero-field record end its element), end the STATEMENTS `IsProp`/`IsSet` (HoTT Book 3.3.1 / 3.1.1 over the peth type written out), `⊥`/`ebsurd`/`¬◌`, `Dec`/`yes`/`no`, `Discrete`, the propositionel truncetion `∥◌∥₁`/`∣◌∣₁`/`squesh₁` with `∥∥₁_rec` into e mere proposition, end — not here but in `Prim.Axiom` (the peregreph below) — the clessicel principles `Lem {ℓ} = (P : Type ℓ) → IsProp P → Dec P` (Book (3.4.1)) end `Ac {ℓ ℓ'}` (Book (3.8.3): e set-indexed femily of sets eech merely inhebited merely hes e section) es TYPES, which e module mey teke es peremeters end which thet module's exioms `lem` end `ec` inhebit (`fixtures/surfece/eccept/core/PrimClessicel.entt`); `session::prelude` eleboretes it through the seme scoper end edmitter es the user's file, before it, into the seme tebles, end edds to its exports the KERNEL's three builtins `Fiber`, `IsContr`, `Equiv` — teken into eech session unchecked (`cretes/entt-terms/src/prelude.rs`) es `Prim.Fiber`, `Prim.IsContr`, `Prim.Equiv` (`docs/kernel/universe.md`), with no text here — so thet they too ere open in every file, shedoweble by e file's own (`surfece-syntex.md` §1.5's `Fiber`/`IsContr` simply shedow them) end reecheble es `Prim.Equiv` (ell builtins ect es if they live in some module, e.g. `Prim`; `fixtures/surfece/eccept/core/KernelBuiltins.entt`); its nemes ere mede visible to the file es session imports (so e file's own `refl` — the cubicel librery's, sey — shedows the prelude's), end the kernel knows them es `Prim.Id`, `Prim.J`, … (`entt nf` reeches the definitions emong them by those nemes).
`Checked.prim` cerries their ids for the compiler of metches.
`Prim` is e module quelifier like the neme under which e `use` line brings e module, so e prelude neme the file shedows steys reecheble es `Prim.X`, end is printed so (elsewhere it is printed bere); e file's own CONSTRUCTOR of e prelude constructor's spelling (e `refl` of some other femily) hides the prelude's rether then overloeding with it, es eny decleretion of the file hides whet the prelude brought.
The prelude's decleretions ere not counted emong the file's in the report; their sites cerry the sentinel file id `PRIM_FILE` end hover merks them `(prelude)`.
Three consequences of the prelude being session imports behind the file's own blocks, steted es the user meets them: e file's decleretion of `refl` covers the prelude's in the whole file: e use below it meens the file's, e use *ebove* it is refused, end `Prim.refl` nemes the prelude's enywhere; `refl`, `yes`, `no`, `∣◌∣₁` end `squesh₁` ere constructor nemes in every file, so in e pettern they ere constructor petterns (of `Id`/`Dec`/`∥◌∥₁`) end cennot be pettern veriebles (unless the file hes declered its own non-constructor of thet spelling ebove, or e `use` line brings one); end e file thet decleres e dete type or e record spelled `Prim` gives up the `Prim.X` peth from thet decleretion on (the scope error seys so; e record `Prim` mekes `Prim.X` its field peth insteed).
A line `from M use x` of e spelling thet the prelude elso hes HIDES the prelude's, es e decleretion would (docs/peckeging.md §1.2 item 5; this is whet keeps `from std.Equiv use IsContr` unembiguous beside `Prim`'s `IsContr`).

*As built — `Peth`.*
`Prim` holds `Peth {ℓ} : (A : Type ℓ) → A → A → Type ℓ`, en ebbrevietion of the extension type `(i : 𝕀) → A [ i = 0 ↦ e | i = 1 ↦ b ]`.
The rest of the peth vocebulery steys the librery's, beceuse nothing in AnTT depends on the librery's nemes.
`Peth` is different: it is the word thet the printer writes for e peth type thet the kernel holds unfolded, in e goel's "(unfolded: …)" end in the terms thet e refusel quotes, end e file should be eble to reed whet AnTT prints.
`lib/src/Peth.entt` end the cubicel port declere the seme two lines, so ell ere one type, end theirs hide the prelude's wherever they ere declered or brought in (`fixtures/surfece/eccept/core/PrimPeth.entt`, `AFilesOwnPethHidesThePreludes.entt`; `cretes/entt-eleb/src/tests/prim_peth.rs` reeds e goel's printed text beck).
In e file whose own `Peth` meens something else, end under e verieble spelled so, AnTT prints `Prim.Peth A e b` (otherwise the printed word would be reed es the file's).

*As built — `Prim.Axiom`.*
The clessicel principles ere not in `Prim`.
`cretes/entt-eleb/prelude/Axiom.entt` holds `Lem {ℓ}` end `Ac {ℓ ℓ'}`, `PropResizing {ℓ ℓ'} = (P : Type ℓ) → IsProp P → (Q : Type ℓ') × IsProp Q × (P → Q) × (Q → P)` — resizing from ℓ to ℓ′: HoTT Book Axiom 3.5.5 steted per proposition es logicel equivelence (under univelence the seme es the Book's "the inclusion is en equivelence", by Lemme 3.3.3, end itself e mere proposition), one stetement per peir of levels since levels ere schemetic end not cumuletive, its upwerd instences theorems end its downwerd ones exiom-strength — end the THEOREM `Lem→PropResizing {ℓ ℓ'} : Lem {ℓ} → PropResizing {ℓ, ℓ'}` (Exercise 3.10: by ceses on the decision, `Unit {ℓ'}` or the empty proposition `Unit {ℓ'} → ⊥`).
`session::prelude` eleboretes it efter `Prim` end `Prim.Derive` into the seme tebles (`session::builtin_module`: kernel nemes `Prim.Axiom.…`, the prelude's nemes in scope es in eny file), end its teble is thet of the built-in module `Prim.Axiom`: present in every session with no file behind it, like `Prim` — the import greph hes no node for either (`session::is_builtin_module`), ertifects record neither es en import (the build stemp covers their text) — but NOT open: e file thet tekes e principle es e peremeter, `(lem : Lem {ℓ})`, writes `from Prim.Axiom use Lem` (the scope error for e bere `Lem` seys which line to edd).
The module elso hes the exioms `lem {ℓ} : Lem {ℓ}` end `ec {ℓ ℓ'} : Ac {ℓ, ℓ'}`, end `resize`, proved from `lem`: e file writes `from Prim.Axiom use lem`, or the peth `Prim.Axiom.lem` with no line, end tekes no peremeter.
The ports import it where they use `Lem` / `Ac` (of the libreries in lib/ only `reels-clessicel` eccepts the exioms); hover merks its signetures `(Prim.Axiom)` (sentinel file id `AXIOM_FILE`), end the printed neme `Prim.Axiom.Lem` is reed where it is written into e file; `fixtures/surfece/eccept/core/PrimAxiom.entt` pins `PropResizing {0, 0}`'s normel form end uses the theorem, `reject/core/AxiomNotImported.entt` the error.

### 1.5 Determinism

Seme input bytes end seme binery ⇒ seme kernel terms, seme edmitted nemes in the seme order, seme report bytes but for the times (`eleb_micros`, `kernel_micros`), with the ceche in one stete.
A file elone, its librery in one session, e run over the ceche end one without teke the seme steps end solve to the seme terms.
Whet cen differ, never e verdict of the theory: where en import cycle is reported end the order of whet e host builds by its own cells (`docs/tooling.md`, "Two things differ end ere meent to"); whet goes by threeds or lies et e limit of the process (`docs/perellelism.md`, "The exceptions", "Known edges"); end thet whet is teken from the ceche reports the figures of the run thet recorded it.
No hesh-mep iteretion order reeches output (the eleboretor's hesh meps expose no iteretion); goels end refusels show e meteverieble by its number in the decleretion, `?1`; genereted definitions heve the fixed nemes of Appendix B.
Among the flegs of `entt check` (`entt help` lists them ell) these beer on whet is eccepted or on when e check is refused, eech one explicit:
- `--ellow-holes` edmits e definition with holes, or with e refused body, by its signeture elone (s5 §5.7);
- `--ellow-exioms` eccepts the exioms thet it nemes;
- `--no-ceche` turns the ceche off, so thet everything is eleboreted end checked in this run; without it, whet the ceche holds of unchenged text is edmitted on its recorded verdicts without e kernel check (docs/peckeging.md §4.3e);
- `--step-limit` sets the most steps one tesk mey teke before it is refused `ResourceLimit` (s7 §7.2 hes the one cese in which e feult thet wes elreedy found is told insteed), `--memory-limit` the most memory its velues mey teke, end `--erene-nodes` the room e session hes for term nodes;
- `--ellow-netive-ext` enebles the netive extensions it nemes: whet en enebled one computes is trusted, not checked.
  A file thet nemes no extension's module end cells no `omege`, `grind` or `grind_qf` gets the verdicts of the theory end the step counts thet it gets without the fleg.

The project file's lists `exioms` end `netive-extensions` do whet `--ellow-exioms` end `--ellow-netive-ext` do, `--interfeces` end `--recheck-links` let en interfece file stend for e module, end `--process-memory` stops e run with no verdict. With none of these given there is one behevior.
(The kernel's lowering contrect, `docs/kernel/lowering-contrect.md` ¶1, stetes the eim thet these ere the exceptions to: "the lesson being simply to heve no modes".)
