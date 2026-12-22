















    `HU2CoeAtAComposite` and its reject state their equation so too, `Sub T [⊤ ↦ lhs]` with the right side as the
    body, so that the display's letters can stand as `let`s.
    the body. (`E1AtTwoSorts` has a record of two paths.)
    to a continuation (`C8…`, `J8EqualityOfForms…`). `L1…` states an equation of elements so, as `P u → P v`.
  (everything unfolded) must equal the sidecar `<Name>.core.nf` beside it, byte for byte apart
  - a row's EXTENT, as `Sub T [faces ↦ …]` with `in_s` of the constant as the body (`…LandsInItsExtent`).
  - a typing, or the truth of a cofibration (an application to `*`).
  - an equation of elements, as `Path T lhs rhs`, with one of the two sides (or a third term equal to both) as
  - an equation of FORMS or of levels, as `J → J'` with the identity as the body. Several at once are handed
  `-- twin: accept/<area>/<Name>.core.antt; broken: <what>`. The twin is named there and not by the suffix
  `ErrorKind` (`TypeMismatch`, `MetaInKernel`, `LevelScope`, …) or one of the front end's own kinds,
  `HU2CoeAtAComposite`, `J0CasesNeedEveryCase`. File names are ASCII: Δ2 is spelled `Delta2`, HE.1a `HE1a`,
  `Parse`, `UnboundName` (a definition mentioning itself or a later definition fails there,
  `Twin`, because one accept fixture is the twin of several. Where the twin is a fixture of an older area, the
  a must-reject program that fails for an unrelated reason has tested nothing.
  An optional second line `-- nf: <definition>` names a definition whose β-normal form
  before the kernel is asked), `AmbiguousName` (a bare constructor name that constructors of
  bound in its own telescope, so a generator can read off the telescope what it may instantiate.
  compiler's must convert; and texts that the rules refuse, each with its code and, for many, its remedy. Its own `README.md` says what a folder holds; `crates/antt/tests/matches_terms.rs` runs them.
  from trailing whitespace.
  header `-- expect: reject [Kind] <definition>`, where `Kind` is a variant of the kernel's
  in a reject one. (Where the declaration itself is what is refused there is no `claim`.) Everything generic is
  language cannot express), and `<definition>` names the definition in which the
  line also names the definition meant.
  number hold an equation that sections 19 and 20 say AnTT does NOT have.)
  rejection must arise (omit it only for a `Parse` error before any definition is read).
  Rejection with a different kind, or in a different definition, is a failure, not a pass —
  several sorts bear: write `X.c`) and `NotStrictlyPositive` (a data declaration the signature
  X1-face `X1Face`. (`B5Read…`, `B6Read…` and `B6…Reading` hold the clauses B5ᴰ and B6ᴰ. `E…` and `G…` without a
# fixtures/ — programs with pinned verdicts
## Surface-language fixtures (`surface/`)
## Two folders that are no trees of accept and reject
(`--allow-native-ext nat,char,string`). They have a tree of their own because the other tests that walk `surface/`
(`ANTT_BLESS_REPORT_GOLDENS=1 cargo test -p antt --test antt_report`) means reading the new report
(`crates/antt-elab/src/tests/axioms.rs`). `-- nf:` and
(`ImplicitRequired`, `TypeMismatch`, `ConstructorOfWrongType`, `NotStrictlyPositive`,
(`native_fixture_gate`, in the same file) in a run that enables the `nat`, `char` and `string` extensions
(`surface_fixture_gate`). Each is a module of the library `accept` or `reject`, so a `mod` line names it:
(docs/packaging.md §2.2), so `surface/reject/core/TypeMismatch.antt` is the module `reject.core.TypeMismatch`, and its items'
(for error texts the specification fixes, such as a missing case's clause skeleton). A fixture in which several declarations are
- `accept/<area>/<Name>.core.antt` — must check. Its first line is the header `-- expect: accept`.
- `calls/`: a corpus of attacks on the spot where a recursive call is served, with tables of what AnTT must say of each. Its own `README.md`; `crates/antt/tests/calls_table.rs`.
- `matches/`: small projects that hold the compiler of matches to `docs/elaborator/matches/`: a function's clauses beside a term for it that the compiler did not make, with which the
- `reject/<area>/<Name>.core.antt` — must be rejected, for a stated reason: its first line is the
- A name begins with the id of the chief row it holds: `G1HcomGoesUnderASharedConstructor`,
- A reject fixture that has a twin names it on line 3, with the part that was broken:
- Beside the declarations and helpers it needs, a file has ONE definition: `row` in an accept fixture, `claim`
- Line 2 is `-- theory: <ids>`, parted by ", ": rows, rules inside a row (J0.7a, P6.β), section numbers.
- What the definition's type states:
`-- expect: accept-with-axioms` — every declaration admitted or an axiom, and the file declares or rests on an
`-- expect: accept-with-holes` — every declaration admitted or a holed one admitted by its
`-- expect:` header. In a new fixture mark a definition `abbrev` unless the fixture is about what unfolds, so
`-- flags: --allow-holes` line among them states the verdict under that switch of
`-- message:` lines read `<user> -> <axiom>` and pin entries of the user's `depends_on_axioms` (the file's own axiom bare, another
`.antt` in such a tree carries the same header (accept, or `reject [Kind] <name>` for the
`<area>` follows the design's topic files under `docs/kernel/` (core, cubical, universe,
``-- twin: accept/<area>/<Name>.core.antt; its `<definition>`; broken: <what>``.
`accept/Lib.antt` lists the areas and `accept/<area>.antt` the area's fixtures (`report/Lib.antt` lists `report`'s
`antt check` (the only one there is; the gates, the report goldens and the steps oracle all honor
`antt report fixtures/surface/report/<Name>.antt` run from the workspace root with the wall-clock counters
`cargo run -p antt -- check fixtures/surface/reject/core/TypeMismatch.antt`.
`crates/antt/tests/incremental_oracle.rs`, runs over it).
`depends_on_holes`. The `holes/` areas and the library `libraries/holes/` hold these. A fourth verdict takes no flags line:
`DependsOnUnadmitted`, …; `crates/antt-elab/src/elab/error.rs`), the pseudo-kind `Unsolved` for a
`match-equation-solves-a-variable-by-what-stands-after-it` under `IndexEquationNotSolved`). Write the `-- message:` and `-- flags:` lines before these two kinds:
`mod` line of its parent, from `src/Lib.antt` down, so a new fixture there is a file and a line; a file
`native/accept/<Name>.antt` and `native/reject/<Name>.antt` are surface fixtures read the same way
`surface/`, described last):
`surface/accept/<area>/<Name>.antt` and `surface/reject/<area>/<Name>.antt` are programs in
`surface/accept`, `surface/reject` and `surface/report` are three libraries, each with its project file
`surface/libraries/<lib>/` are LIBRARY fixtures (docs/packaging.md §2.2): a tree with a
`surface/report/<Name>.antt` are programs whose point is the REPORT they produce — holes with
`where` function hides one, in names that are given as data, and in the kernel's refusals.
a `.nf` sidecar work as above (the file is plain `.antt`, so the editor front ends read it as the
A library may carry a `README.md`
a unit test of `antt-elab` still checks each such fixture by the equations too, and holds a reject
accept/reject fixtures carry such a golden too (an obligation's `decided_by`, a skipped
against the program's comments before committing it, never pinning whatever was printed.
against, so the expectation is argued. Names in fixtures follow AnTT's convention: types
An older fixture may say that a match "goes by index equations" where the match now states none;
and `crates/antt/tests/theory_index.rs` holds the tables and the headers to each other.
and no per-run judgment; and a fixture joins the gate in the same change that makes the
and part of `./devloop.sh`): it walks this directory in sorted order, loads every fixture into a
and step counts zeroed (`crates/antt/tests/report.rs` `report_goldens`; the verdict surface gate
argued comments, and is checked only through the golden `<Name>.report.json` beside it, which is
axiom that its library's project file lists under `"axioms"`. The gate also holds the run's list of axioms to what the kernel holds with no body. Its
behavior is committed, never the checker's current output; there is no known-failures list
beside its project file saying what it is for; `libraries/incr/` is the one whose modules exist
call the accept/reject fixtures go through. Every library fixture, accept or reject, also requires the modules it imports to be admitted (the reject is about a declaration of the file itself). To try
declaration that must end rejected and the kind of its first error — an elaborator kind
declaration withheld because a metavariable was left undetermined (no error; its `-- message:`
dependent, an error's `related`, the notes on an accepted declaration, which no header line can pin). A golden is expected output like any fixture: renewing one
does not walk this tree, since a file with holes is neither an accept nor a reject fixture). A few
Each kernel fixture is one file in the textual core format (`crates/antt-text`), with the
each other (`from basic.Data.Nat use ℕ, suc as s`; module name = the library's name and the path below `src/`; each file is named by a
elaborated term, the kernel's own kind — while no other declaration may be rejected (one with
enable nothing. To try one: `cargo run -p antt -- check --allow-native-ext nat
extension `.core.antt` that every core file carries (plain `.antt` is the surface language; the
extension alone decides which front end a file belongs to — the `-- expect:` header pins the
file by hand: `cargo run -p antt -- check fixtures/reject/core/Russell.core.antt`.
file is no fixture of this gate: the parser's refusals of a misplaced `axiom` are unit tests
fixture's line `-- by the equations: <text>`, the words of that refusal, as the gate holds `-- message:`.
fixtures itself), and a new fixture is a file and a line there. Those files of `mod` lines are no fixtures and have no
fixtures/native/accept/Arithmetic.antt`.
for INCREMENTAL checking — each depends on the others in one stated way, and its README tabulates
fresh session on the kernel's large stack, and reports every failure at the end. It refuses to
get one verdict. A line `-- code: <code> <name>` pins the code of the first error of a declaration that line 1 or an `-- also:` line
hand-written project file `antt-project.json` at its root and modules under `src/`, importing
holes is allowed: that is how a dependent's rejection is provoked). Optional `-- message: <text>`
import-related scope errors) and the gate checks it exactly as `antt check` would: through the
In our own tests every core fixture is also held to its header by the reference checker, which is not published,
it), so that a reader goes from a row to its fixtures and back. `docs/kernel/theory-index.md` has the tables,
it; a `-- flags:` line anywhere else is refused), and with it a third verdict is available:
its `-- message:` lines read `<user> -> <holed>` and pin entries of the user's
kernel agree with it, so the gate is green at every commit and a fixture, once in, never
kernel names begin so. So it is with `native/accept` and `native/reject`.
library `libraries/axioms/` hold these; a reject fixture may import a module that declares an axiom. A refusal that stops the whole
lines are matched against the reported obligations), `HasHoles` for one that has goals and no error, or, when the kernel rejected the
lines right after line 1 each pin one line the rendered errors of that declaration must contain
means every declaration must be admitted; `-- expect: reject [Kind] <name>` names the one
module's by its whole name); `<user> ->`, with nothing after the arrow, pins that the user rests on none. The `axioms/` areas and the
more than three lines, after its first or second line), then comments saying *why* this program must be accepted or
names (`docs/elaborator/messages-as-data.md`): the compiler of matches has several codes under one kind (`match-no-step-solves-the-equation` and
names it on the last line of its comment instead:
of the specification of the compiler of matches, `docs/elaborator/matches/` (one file a
one: `cargo run -p antt -- check fixtures/surface/libraries/basic/src/App/Main.antt`.
only *expected*
only skipped because it rests on a refused one too (`[DependsOnUnadmitted]`). So a file of pairs of spellings pins that both of a pair
other tests that read a header stop at the first line that they do not know. In a head comment "matches §11.5" is rule 11.5
pass vacuously: an accept fixture that admits no definition fails, and so does an empty tree. To try one
probe's outcome, an unreachable hole: each has a `-- report: <what it pins>` first line and the
project file above it, its imports read and elaborated first — `session::check_path`, the same
refused names the others on lines `-- also: [Kind] <name>`, one each: every one of them must end rejected with that kind, one that is
regresses.
rejected, citing the design (`docs/…`) — AnTT has no reference implementation to be byte-exact
Same header convention, read per declaration: `-- expect: accept`
section, `sNN.md`). A
signature, at least one of the latter (`docs/elaborator/s5-metavariables.md` §5.7);
signatures, eliminators, kan-data, indexed-families, hits, …). A reject fixture's honest twin — the nearby program
so the pair is reviewed together. Where one accept fixture is the twin of several, each reject fixture
surface language; the `-- expect:` line pins the verdict only). `<area>` follows the elaborator specification's
that holds `mod` lines alone is no fixture: it has no `-- expect:` header and must be accepted; an accept fixture that holds `use` and `mod` lines alone admits nothing, and need not). Every
that it tests what it names and not what is abstract, and `pub` only what another module names.
that must be accepted — lives under `accept/` in the same area with the same name plus `Twin`,
The area `theory` is keyed by the rows of the written theory (`docs/kernel/theory.md` and the files beside
The contract is AnTT's default:
The directory and the header must agree (the gate checks it), so a file read on its own says
The gate is `crates/antt/tests/fixture_gate.rs` (`cargo test -p antt --test fixture_gate`,
the surface language (`docs/surface-syntax.md`, elaborated per `docs/elaborator/`), checked
their goals (context entries, the assumed cofibration, the boundary a filler must extend), a
through the elaborator and the kernel's front door by the second test in the same gate
To try one by hand:
topics (core, records, signatures, clauses, cubical, …).
UpperCamelCase, all else snake case; many texts use camel case or kebab-case.
verdict and nothing else), under one of two trees (surface-language fixtures live under a third,
What AnTT prints about a fixture still writes the fixture's own items bare, except where a binder, a label or a
what it expects. After the header come the two license lines (within a header of
which declarations a given edit must re-elaborate (the incremental-checking oracle,
within 20 million of its steps for a declaration.
