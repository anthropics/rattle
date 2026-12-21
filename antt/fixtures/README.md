# fixtures/ — programs with pinned verdicts

Each kernel fixture is one file in the textual core format (`crates/antt-text`), with the
extension `.core.antt` that every core file carries (plain `.antt` is the surface language; the
extension alone decides which front end a file belongs to — the `-- expect:` header pins the
verdict and nothing else), under one of two trees (surface-language fixtures live under a third,
`surface/`, described last):

- `accept/<area>/<Name>.core.antt` — must check. Its first line is the header `-- expect: accept`.
  An optional second line `-- nf: <definition>` names a definition whose β-normal form
  (everything unfolded) must equal the sidecar `<Name>.core.nf` beside it, byte for byte apart
  from trailing whitespace.
- `reject/<area>/<Name>.core.antt` — must be rejected, for a stated reason: its first line is the
  header `-- expect: reject [Kind] <definition>`, where `Kind` is a variant of the kernel's
  `ErrorKind` (`TypeMismatch`, `MetaInKernel`, `LevelScope`, …) or one of the front end's own kinds,
  `Parse`, `UnboundName` (a definition mentioning itself or a later definition fails there,
  before the kernel is asked), `AmbiguousName` (a bare constructor name that constructors of
  several sorts bear: write `X.c`) and `NotStrictlyPositive` (a data declaration the signature
  language cannot express), and `<definition>` names the definition in which the
  rejection must arise (omit it only for a `Parse` error before any definition is read).
  Rejection with a different kind, or in a different definition, is a failure, not a pass —
  a must-reject program that fails for an unrelated reason has tested nothing.

The directory and the header must agree (the gate checks it), so a file read on its own says
what it expects. After the header come the two license lines (within a header of
more than three lines, after its first or second line), then comments saying *why* this program must be accepted or
rejected, citing the design (`docs/…`) — AnTT has no reference implementation to be byte-exact
against, so the expectation is argued. Names in fixtures follow AnTT's convention: types
UpperCamelCase, all else snake case; many texts use camel case or kebab-case.

`<area>` follows the design's topic files under `docs/kernel/` (core, cubical, universe,
signatures, eliminators, kan-data, indexed-families, hits, …). A reject fixture's honest twin — the nearby program
that must be accepted — lives under `accept/` in the same area with the same name plus `Twin`,
so the pair is reviewed together. Where one accept fixture is the twin of several, each reject fixture
names it on the last line of its comment instead:
``-- twin: accept/<area>/<Name>.core.antt; its `<definition>`; broken: <what>``.

The area `theory` is keyed by the rows of the written theory (`docs/kernel/theory.md` and the files beside
it), so that a reader goes from a row to its fixtures and back. `docs/kernel/theory-index.md` has the tables,
and `crates/antt/tests/theory_index.rs` holds the tables and the headers to each other.
- A name begins with the id of the chief row it holds: `G1HcomGoesUnderASharedConstructor`,
  `HU2CoeAtAComposite`, `J0CasesNeedEveryCase`. File names are ASCII: Δ2 is spelled `Delta2`, HE.1a `HE1a`,
  X1-face `X1Face`. (`B5Read…`, `B6Read…` and `B6…Reading` hold the clauses B5ᴰ and B6ᴰ. `E…` and `G…` without a
  number hold an equation that sections 19 and 20 say AnTT does NOT have.)
- Line 2 is `-- theory: <ids>`, parted by ", ": rows, rules inside a row (J0.7a, P6.β), section numbers.
- A reject fixture that has a twin names it on line 3, with the part that was broken:
  `-- twin: accept/<area>/<Name>.core.antt; broken: <what>`. The twin is named there and not by the suffix
  `Twin`, because one accept fixture is the twin of several. Where the twin is a fixture of an older area, the
  line also names the definition meant.
- Beside the declarations and helpers it needs, a file has ONE definition: `row` in an accept fixture, `claim`
  in a reject one. (Where the declaration itself is what is refused there is no `claim`.) Everything generic is
  bound in its own telescope, so a generator can read off the telescope what it may instantiate.
- What the definition's type states:
  - an equation of elements, as `Path T lhs rhs`, with one of the two sides (or a third term equal to both) as
    the body. (`E1AtTwoSorts` has a record of two paths.)
  - a row's EXTENT, as `Sub T [faces ↦ …]` with `in_s` of the constant as the body (`…LandsInItsExtent`).
    `HU2CoeAtAComposite` and its reject state their equation so too, `Sub T [⊤ ↦ lhs]` with the right side as the
    body, so that the display's letters can stand as `let`s.
  - an equation of FORMS or of levels, as `J → J'` with the identity as the body. Several at once are handed
    to a continuation (`C8…`, `J8EqualityOfForms…`). `L1…` states an equation of elements so, as `P u → P v`.
  - a typing, or the truth of a cofibration (an application to `*`).

The contract is AnTT's default:
only *expected*
behavior is committed, never the checker's current output; there is no known-failures list
and no per-run judgment; and a fixture joins the gate in the same change that makes the
kernel agree with it, so the gate is green at every commit and a fixture, once in, never
regresses.

The gate is `crates/antt/tests/fixture_gate.rs` (`cargo test -p antt --test fixture_gate`,
and part of `./devloop.sh`): it walks this directory in sorted order, loads every fixture into a
fresh session on the kernel's large stack, and reports every failure at the end. It refuses to
pass vacuously: an accept fixture that admits no definition fails, and so does an empty tree. To try one
file by hand: `cargo run -p antt -- check fixtures/reject/core/Russell.core.antt`.

In our own tests every core fixture is also held to its header by the reference checker, which is not published,
within 20 million of its steps for a declaration.

## Surface-language fixtures (`surface/`)

`surface/accept/<area>/<Name>.antt` and `surface/reject/<area>/<Name>.antt` are programs in
the surface language (`docs/surface-syntax.md`, elaborated per `docs/elaborator/`), checked
through the elaborator and the kernel's front door by the second test in the same gate
(`surface_fixture_gate`). Each is a module of the library `accept` or `reject`, so a `mod` line names it:
`accept/Lib.antt` lists the areas and `accept/<area>.antt` the area's fixtures (`report/Lib.antt` lists `report`'s
fixtures itself), and a new fixture is a file and a line there. Those files of `mod` lines are no fixtures and have no
`-- expect:` header. In a new fixture mark a definition `abbrev` unless the fixture is about what unfolds, so
that it tests what it names and not what is abstract, and `pub` only what another module names.
