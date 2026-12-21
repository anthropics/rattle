# Library fixture `incr` — known answers for incremental checking

Every other library in this tree tests that something CHECKS. This one exists so that a change
to how much `antt check` reuses from its cache can be held to KNOWN answers: each module is small
and depends on the others in a stated way (through a type only, through a body, through a
fixity, through an implicit argument's name, through a constructor spelling's candidate set,
whatever the order in which its imports bring the candidates in, through an import's alias,
through a block's numbering, a where block, an `open`, a derived definition, a `ruleset`, a chain of two
modules), said in its own header comment. The incremental-checking oracle
(`crates/antt/tests/incremental_oracle.rs`) runs over it as one of its trees: that asserts
SOUNDNESS (a cached check equals a fresh one) for every kind of edit. The table below is the
PRECISION half — which declarations a given edit must re-elaborate and which it must be able to
reuse — written down before the reuse rule that is to meet it exists; the rule's change turns
its rows into assertions one at a time, and a row it cannot meet is either a bug or a decision
to record here with its reason.

Every module is an `accept` fixture of the surface gate as well, so the tree always checks.

**`EDITS.jsonl` is made by a program: write it anew after a change to a module here, or to a kind of edit.** It holds every edit that the
oracle makes of this tree, a line an edit: the kind, the site, the file, the byte range, the new text. A test inside antt-elab
(`crates/antt-elab/src/tests/edits.rs`) makes those edits under a HOST, which builds these modules through the surface builder, at tickets
and at ranges of the text, and holds a check from the groups' records to one from nothing. The oracle cannot do that itself: what turns a text into
calls of the builder is private to antt-elab. The oracle's test `the_edits_of_the_fixture_are_written_down` fails if the file is not what it would write
today, and says how to write it: `ANTT_ORACLE_REWRITE=1 cargo test -p antt --test incremental_oracle the_edits_of_the_fixture_are_written_down`.

Rewrites, Eliminates, Matches, Opens and Searches (and Shapes and Hidden, which they import) have no rows in the table
below. They are here for the oracle's test `incremental_oracle_every_edit_of_the_fixture`: the first five's declarations make the elaborator look into an IMPORT's
declarations (a constructor's fields, a record's fields, a body) that their own text does not name.
Paths, the two modules below it, NamesByPath, PathsNamed and PathsNamedBeside have no rows either, and are here for the same test: whether a path may be written hangs on the
`pub` of the `mod` lines below Paths, and when one loses its `pub` the items that the path names have not changed.
NamesByPath and PathsNamed are one text under two names, one that sorts before the modules that it names and one that sorts after: that fault showed in the second alone.

## The import graph

```text
Base ← Defs ← TypeOnly, Unfolds, Named, Where, Mid
Mid ← Top
Base ← Ops ← ParsesWith, NeverUses
Base ← Blocks, Recs, Cands
Base ← Order               (two definitions whose order of admission decides a third's steps)
Base ← StandsUnder ← StandsF;  Base, Mid ← StandsQ;  Base, StandsF, StandsQ ← Stands   (two modules whose heights decide a third's body)
DerivA ← DerivB            (`hlevel` over derived definitions; DerivB lists DerivA's lemma)
DerivP                    (imports nothing: what is derived for a type with parameters, and users in a block)
Twins                     (imports nothing: two data types)
Base, Twins ← Spelled     (two constructors of two data types under one spelling)
Base, Twins ← Lines       (the same through two `use` lines of one module)
Prints                    (imports nothing)
Base, Prints ← Aliased    (two imports under aliases, one name that both export)
Base ← Sets ← UsesSets ← SetsAbove   (`ruleset`s: a set, a set with a `←` member, sets that list sets, across modules)
Base ← Does               (a `do` block, which names `◌>>=◌` and `◌>>◌` with no token of its own)
Base ← Shapes             (declarations to look into: parameters, an indexed family, a path constructor, nested records)
Base, Sets, Defs, Shapes ← Rewrites   (`rw`, whose search goes under constructors, through records and into definitions)
Base, Shapes ← Eliminates, Matches    (`elim`; clauses: what the clause compiler asks of a data type)
Base, Shapes ← Opens      (an `open` of a value reached by projections: two records that only the elaborator looks up)
Base ← Hidden ← Searches  (`rw` and `simp` search a value whose constructor's field type their text does not show)
Base ← HeaderNames;  Base ← HeaderOps;  Base, HeaderOps ← HeaderPasses ← HeaderPassedTo   (a `use` line that names a record's field, which no declaration of its module uses)
Base, Twins ← Names ← NamesByName, NamesDotted, NamesOwn, NamesPrinted, NamesMidway ← NamesFar, NamesPrintedFar, NamesPrintedWhole, NamesPrintedPackage   (a module's TABLE: rows that are named, printed, passed on, or used by nobody; and a whole name that is printed where the module itself has, or gets, something named `incr`, as the library is)
Paths, Paths.Inner, Paths.Inner.Deep ← NamesByPath, PathsNamed, PathsNamedBeside   (modules named by a path with no `use` line: by the whole path, and down from a line's qualifier)
```

## Expected answers, per edit

"Re-elaborates" lists what a correct rule MUST re-elaborate (reusing any of it is unsound);
"reusable" lists what a precise rule CAN install from its records (re-elaborating it is merely
wasteful). Declarations not named are untouched files' declarations that nothing connects to
the edit. A declared fixity is part of the group that declares the operator, so it is in that
group's key. A group's key does NOT cover the names declared above it or its imports' export
sets: which declaration each written name denotes (and each constructor spelling's candidate
