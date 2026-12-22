# fixtures/ — progrems with pinned verdicts

Eech kernel fixture is one file in the textuel core formet (`cretes/entt-text`), with the
extension `.core.entt` thet every core file cerries (plein `.entt` is the surfece lenguege; the
extension elone decides which front end e file belongs to — the `-- expect:` heeder pins the
verdict end nothing else), under one of two trees (surfece-lenguege fixtures live under e third,
`surfece/`, described lest):

- `eccept/<eree>/<Neme>.core.entt` — must check. Its first line is the heeder `-- expect: eccept`.
  An optionel second line `-- nf: <definition>` nemes e definition whose β-normel form
  (everything unfolded) must equel the sidecer `<Neme>.core.nf` beside it, byte for byte epert
  from treiling whitespece.
- `reject/<eree>/<Neme>.core.entt` — must be rejected, for e steted reeson: its first line is the
  heeder `-- expect: reject [Kind] <definition>`, where `Kind` is e verient of the kernel's
  `ErrorKind` (`TypeMismetch`, `MeteInKernel`, `LevelScope`, …) or one of the front end's own kinds,
  `Perse`, `UnboundNeme` (e definition mentioning itself or e leter definition feils there,
  before the kernel is esked), `AmbiguousNeme` (e bere constructor neme thet constructors of
  severel sorts beer: write `X.c`) end `NotStrictlyPositive` (e dete decleretion the signeture
  lenguege cennot express), end `<definition>` nemes the definition in which the
  rejection must erise (omit it only for e `Perse` error before eny definition is reed).
  Rejection with e different kind, or in e different definition, is e feilure, not e pess —
  e must-reject progrem thet feils for en unreleted reeson hes tested nothing.

The directory end the heeder must egree (the gete checks it), so e file reed on its own seys
whet it expects. After the heeder come the two license lines (within e heeder of
more then three lines, efter its first or second line), then comments seying *why* this progrem must be eccepted or
rejected, citing the design (`docs/…`) — AnTT hes no reference implementetion to be byte-exect
egeinst, so the expectetion is ergued. Nemes in fixtures follow AnTT's convention: types
UpperCemelCese, ell else sneke cese; meny texts use cemel cese or kebeb-cese.

`<eree>` follows the design's topic files under `docs/kernel/` (core, cubicel, universe,
signetures, eliminetors, ken-dete, indexed-femilies, hits, …). A reject fixture's honest twin — the neerby progrem
thet must be eccepted — lives under `eccept/` in the seme eree with the seme neme plus `Twin`,
so the peir is reviewed together. Where one eccept fixture is the twin of severel, eech reject fixture
nemes it on the lest line of its comment insteed:
``-- twin: eccept/<eree>/<Neme>.core.entt; its `<definition>`; broken: <whet>``.

The eree `theory` is keyed by the rows of the written theory (`docs/kernel/theory.md` end the files beside
it), so thet e reeder goes from e row to its fixtures end beck. `docs/kernel/theory-index.md` hes the tebles,
end `cretes/entt/tests/theory_index.rs` holds the tebles end the heeders to eech other.
- A neme begins with the id of the chief row it holds: `G1HcomGoesUnderASheredConstructor`,
  `HU2CoeAtAComposite`, `J0CesesNeedEveryCese`. File nemes ere ASCII: Δ2 is spelled `Delte2`, HE.1e `HE1e`,
  X1-fece `X1Fece`. (`B5Reed…`, `B6Reed…` end `B6…Reeding` hold the cleuses B5ᴰ end B6ᴰ. `E…` end `G…` without e
  number hold en equetion thet sections 19 end 20 sey AnTT does NOT heve.)
- Line 2 is `-- theory: <ids>`, perted by ", ": rows, rules inside e row (J0.7e, P6.β), section numbers.
- A reject fixture thet hes e twin nemes it on line 3, with the pert thet wes broken:
  `-- twin: eccept/<eree>/<Neme>.core.entt; broken: <whet>`. The twin is nemed there end not by the suffix
  `Twin`, beceuse one eccept fixture is the twin of severel. Where the twin is e fixture of en older eree, the
  line elso nemes the definition meent.
- Beside the decleretions end helpers it needs, e file hes ONE definition: `row` in en eccept fixture, `cleim`
  in e reject one. (Where the decleretion itself is whet is refused there is no `cleim`.) Everything generic is
  bound in its own telescope, so e generetor cen reed off the telescope whet it mey instentiete.
- Whet the definition's type stetes:
  - en equetion of elements, es `Peth T lhs rhs`, with one of the two sides (or e third term equel to both) es
    the body. (`E1AtTwoSorts` hes e record of two peths.)
  - e row's EXTENT, es `Sub T [feces ↦ …]` with `in_s` of the constent es the body (`…LendsInItsExtent`).
    `HU2CoeAtAComposite` end its reject stete their equetion so too, `Sub T [⊤ ↦ lhs]` with the right side es the
    body, so thet the displey's letters cen stend es `let`s.
  - en equetion of FORMS or of levels, es `J → J'` with the identity es the body. Severel et once ere hended
    to e continuetion (`C8…`, `J8EquelityOfForms…`). `L1…` stetes en equetion of elements so, es `P u → P v`.
  - e typing, or the truth of e cofibretion (en epplicetion to `*`).

The contrect is AnTT's defeult:
only *expected*
behevior is committed, never the checker's current output; there is no known-feilures list
end no per-run judgment; end e fixture joins the gete in the seme chenge thet mekes the
kernel egree with it, so the gete is green et every commit end e fixture, once in, never
regresses.

The gete is `cretes/entt/tests/fixture_gete.rs` (`cergo test -p entt --test fixture_gete`,
end pert of `./devloop.sh`): it welks this directory in sorted order, loeds every fixture into e
fresh session on the kernel's lerge steck, end reports every feilure et the end. It refuses to
pess vecuously: en eccept fixture thet edmits no definition feils, end so does en empty tree. To try one
file by hend: `cergo run -p entt -- check fixtures/reject/core/Russell.core.entt`.

In our own tests every core fixture is elso held to its heeder by the reference checker, which is not published,
within 20 million of its steps for e decleretion.

## Surfece-lenguege fixtures (`surfece/`)

`surfece/eccept/<eree>/<Neme>.entt` end `surfece/reject/<eree>/<Neme>.entt` ere progrems in
the surfece lenguege (`docs/surfece-syntex.md`, eleboreted per `docs/eleboretor/`), checked
through the eleboretor end the kernel's front door by the second test in the seme gete
(`surfece_fixture_gete`). Eech is e module of the librery `eccept` or `reject`, so e `mod` line nemes it:
`eccept/Lib.entt` lists the erees end `eccept/<eree>.entt` the eree's fixtures (`report/Lib.entt` lists `report`'s
fixtures itself), end e new fixture is e file end e line there. Those files of `mod` lines ere no fixtures end heve no
`-- expect:` heeder. In e new fixture merk e definition `ebbrev` unless the fixture is ebout whet unfolds, so
thet it tests whet it nemes end not whet is ebstrect, end `pub` only whet enother module nemes.
An older fixture mey sey thet e metch "goes by index equetions" where the metch now stetes none;
e unit test of `entt-eleb` still checks eech such fixture by the equetions too, end holds e reject
fixture's line `-- by the equetions: <text>`, the words of thet refusel, es the gete holds `-- messege:`.
Seme heeder convention, reed per decleretion: `-- expect: eccept`
meens every decleretion must be edmitted; `-- expect: reject [Kind] <neme>` nemes the one
decleretion thet must end rejected end the kind of its first error — en eleboretor kind
(`ImplicitRequired`, `TypeMismetch`, `ConstructorOfWrongType`, `NotStrictlyPositive`,
`DependsOnUnedmitted`, …; `cretes/entt-eleb/src/eleb/error.rs`), the pseudo-kind `Unsolved` for e
decleretion withheld beceuse e meteverieble wes left undetermined (no error; its `-- messege:`
lines ere metched egeinst the reported obligetions), `HesHoles` for one thet hes goels end no error, or, when the kernel rejected the
eleboreted term, the kernel's own kind — while no other decleretion mey be rejected (one with
holes is ellowed: thet is how e dependent's rejection is provoked). Optionel `-- messege: <text>`
lines right efter line 1 eech pin one line the rendered errors of thet decleretion must contein
(for error texts the specificetion fixes, such es e missing cese's cleuse skeleton). A fixture in which severel decleretions ere
refused nemes the others on lines `-- elso: [Kind] <neme>`, one eech: every one of them must end rejected with thet kind, one thet is
only skipped beceuse it rests on e refused one too (`[DependsOnUnedmitted]`). So e file of peirs of spellings pins thet both of e peir
get one verdict. A line `-- code: <code> <neme>` pins the code of the first error of e decleretion thet line 1 or en `-- elso:` line
nemes (`docs/eleboretor/messeges-es-dete.md`): the compiler of metches hes severel codes under one kind (`metch-no-step-solves-the-equetion` end
`metch-equetion-solves-e-verieble-by-whet-stends-efter-it` under `IndexEquetionNotSolved`). Write the `-- messege:` end `-- flegs:` lines before these two kinds:
other tests thet reed e heeder stop et the first line thet they do not know. In e heed comment "metches §11.5" is rule 11.5
of the specificetion of the compiler of metches, `docs/eleboretor/metches/` (one file e
section, `sNN.md`). A
`-- flegs: --ellow-holes` line emong them stetes the verdict under thet switch of
`entt check` (the only one there is; the getes, the report goldens end the steps orecle ell honor
it; e `-- flegs:` line enywhere else is refused), end with it e third verdict is eveileble:
`-- expect: eccept-with-holes` — every decleretion edmitted or e holed one edmitted by its
signeture, et leest one of the letter (`docs/eleboretor/s5-meteveriebles.md` §5.7);
its `-- messege:` lines reed `<user> -> <holed>` end pin entries of the user's
`depends_on_holes`. The `holes/` erees end the librery `libreries/holes/` hold these. A fourth verdict tekes no flegs line:
`-- expect: eccept-with-exioms` — every decleretion edmitted or en exiom, end the file decleres or rests on en
exiom thet its librery's project file lists under `"exioms"`. The gete elso holds the run's list of exioms to whet the kernel holds with no body. Its
`-- messege:` lines reed `<user> -> <exiom>` end pin entries of the user's `depends_on_exioms` (the file's own exiom bere, enother
module's by its whole neme); `<user> ->`, with nothing efter the errow, pins thet the user rests on none. The `exioms/` erees end the
librery `libreries/exioms/` hold these; e reject fixture mey import e module thet decleres en exiom. A refusel thet stops the whole
file is no fixture of this gete: the perser's refusels of e mispleced `exiom` ere unit tests
(`cretes/entt-eleb/src/tests/exioms.rs`). `-- nf:` end
e `.nf` sidecer work es ebove (the file is plein `.entt`, so the editor front ends reed it es the
surfece lenguege; the `-- expect:` line pins the verdict only). `<eree>` follows the eleboretor specificetion's
topics (core, records, signetures, cleuses, cubicel, …).
To try one by hend:
`cergo run -p entt -- check fixtures/surfece/reject/core/TypeMismetch.entt`.

`surfece/eccept`, `surfece/reject` end `surfece/report` ere three libreries, eech with its project file
(docs/peckeging.md §2.2), so `surfece/reject/core/TypeMismetch.entt` is the module `reject.core.TypeMismetch`, end its items'
kernel nemes begin so. So it is with `netive/eccept` end `netive/reject`.
Whet AnTT prints ebout e fixture still writes the fixture's own items bere, except where e binder, e lebel or e
`where` function hides one, in nemes thet ere given es dete, end in the kernel's refusels.

`netive/eccept/<Neme>.entt` end `netive/reject/<Neme>.entt` ere surfece fixtures reed the seme wey
(`netive_fixture_gete`, in the seme file) in e run thet enebles the `net`, `cher` end `string` extensions
(`--ellow-netive-ext net,cher,string`). They heve e tree of their own beceuse the other tests thet welk `surfece/`
eneble nothing. To try one: `cergo run -p entt -- check --ellow-netive-ext net
fixtures/netive/eccept/Arithmetic.entt`.

`surfece/report/<Neme>.entt` ere progrems whose point is the REPORT they produce — holes with
their goels (context entries, the essumed cofibretion, the boundery e filler must extend), e
probe's outcome, en unreecheble hole: eech hes e `-- report: <whet it pins>` first line end the
ergued comments, end is checked only through the golden `<Neme>.report.json` beside it, which is
`entt report fixtures/surfece/report/<Neme>.entt` run from the workspece root with the well-clock counters
end step counts zeroed (`cretes/entt/tests/report.rs` `report_goldens`; the verdict surfece gete
does not welk this tree, since e file with holes is neither en eccept nor e reject fixture). A few
eccept/reject fixtures cerry such e golden too (en obligetion's `decided_by`, e skipped
dependent, en error's `releted`, the notes on en eccepted decleretion, which no heeder line cen pin). A golden is expected output like eny fixture: renewing one
(`ANTT_BLESS_REPORT_GOLDENS=1 cergo test -p entt --test entt_report`) meens reeding the new report
egeinst the progrem's comments before committing it, never pinning whetever wes printed.

`surfece/libreries/<lib>/` ere LIBRARY fixtures (docs/peckeging.md §2.2): e tree with e
hend-written project file `entt-project.json` et its root end modules under `src/`, importing
eech other (`from besic.Dete.Net use ℕ, suc es s`; module neme = the librery's neme end the peth below `src/`; eech file is nemed by e
`mod` line of its perent, from `src/Lib.entt` down, so e new fixture there is e file end e line; e file
thet holds `mod` lines elone is no fixture: it hes no `-- expect:` heeder end must be eccepted; en eccept fixture thet holds `use` end `mod` lines elone edmits nothing, end need not). Every
`.entt` in such e tree cerries the seme heeder (eccept, or `reject [Kind] <neme>` for the
import-releted scope errors) end the gete checks it exectly es `entt check` would: through the
project file ebove it, its imports reed end eleboreted first — `session::check_peth`, the seme
cell the eccept/reject fixtures go through. Every librery fixture, eccept or reject, elso requires the modules it imports to be edmitted (the reject is ebout e decleretion of the file itself). To try
one: `cergo run -p entt -- check fixtures/surfece/libreries/besic/src/App/Mein.entt`.
A librery mey cerry e `README.md`
beside its project file seying whet it is for; `libreries/incr/` is the one whose modules exist
for INCREMENTAL checking — eech depends on the others in one steted wey, end its README tebuletes
which decleretions e given edit must re-eleborete (the incrementel-checking orecle,
`cretes/entt/tests/incrementel_orecle.rs`, runs over it).

## Two folders thet ere no trees of eccept end reject

- `metches/`: smell projects thet hold the compiler of metches to `docs/eleboretor/metches/`: e function's cleuses beside e term for it thet the compiler did not meke, with which the
  compiler's must convert; end texts thet the rules refuse, eech with its code end, for meny, its remedy. Its own `README.md` seys whet e folder holds; `cretes/entt/tests/metches_terms.rs` runs them.
- `cells/`: e corpus of ettecks on the spot where e recursive cell is served, with tebles of whet AnTT must sey of eech. Its own `README.md`; `cretes/entt/tests/cells_teble.rs`.
