# The AnTT elaborator — specification

For whoever builds or uses it; kept level with the code (`../overview.md` lists what exists).
Nothing here changes what the kernel accepts or what is definitionally equal: all that the elaborator makes reaches the kernel as finished terms and is checked there (`docs/kernel/lowering-contract.md`, `wire.md`), but for what a run takes on trust, which `docs/what-accepted-says.md` lists.
Papers are cited by section: "SS" is Slattery–Sterling, *Bidirectional elaborators à la carte*; "CA" Cockx–Abel, *Elaborating dependent (co)pattern matching*; "GMM" Goguen–McBride–McKinna, *Eliminating dependent pattern matching*; "EZ" Kovács's elaboration-zoo; "DN" Danielsson–Norell, *Parsing mixfix operators*.

**Contents**, one file a chapter:
- [`s1-pipeline.md`](s1-pipeline.md): §1, crates, phases, the prelude, determinism; [`crates.md`](crates.md): the crates one by one
- [`s2-lexing-layout-mixfix.md`](s2-lexing-layout-mixfix.md): §2, tokens, layout, declarations and expressions, operators
- [`s3-scope-and-resolution.md`](s3-scope-and-resolution.md): §3, scopes, a module's table, who may name what
- [`s4-bidirectional-rules.md`](s4-bidirectional-rules.md): §4, the rule of each form, declarations, implicits, instances, tactics, unfolding
- [`s5-metavariables.md`](s5-metavariables.md): §5, blanks, unification, levels, waiting, the horizon, verdicts
- [`matches/`](matches/README.md): clauses and `elim` to eliminators, with a numbering of its own, cited as "matches §N"
- [`s6-derived-definitions.md`](s6-derived-definitions.md): §6.7, what is derived for each data type
- [`s6-what-the-kernel-is-asked.md`](s6-what-the-kernel-is-asked.md): §6.8, the check that each written clause holds
- [`s7-report-and-formatter.md`](s7-report-and-formatter.md): §7, the report, hovers, the formatter; [`messages-as-data.md`](messages-as-data.md) and [`codes/`](codes/README.md): messages as typed values
- [`appendix-grammar-and-names.md`](appendix-grammar-and-names.md): the grammar; generated and reserved names

Section numbers (§2.4, `matches/` §7) are stable, and are what comments in the code cite; rules have numbers of their own (R4.5.11, C5).

