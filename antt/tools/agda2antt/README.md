# agda2antt — an Agda library, translated to AnTT

Translates modules of an Agda library, as checked by Agda 2.8.0, into AnTT surface modules, starting from Agda's **elaborated** internal syntax rather than its source text: after Agda's type checker, implicit and instance arguments are resolved, `variable`s generalized, module parameters λ-lifted, `with`-functions and pattern-matching lambdas lifted to named definitions, macros run.
It was built for the cubical Agda library (cubical-0.9), whose translation is `port/cubical/src/`; for that library what is left to translate is the cubical core — De Morgan interval terms, `transp`, `hcomp`, `Glue`, higher inductive types — and the clause/record structure.
Names keep Agda's spelling, unless the port's `SPELLINGS.tsv` gives another ("The port tree").
Agda's larger named modules become AnTT modules ("Named modules", under the translation rules).

Two halves:

- `agda/Agda2Antt.agda` runs **inside Agda** (no GHC, no Haskell backend: the `agda` binary is enough).
  It is built into the `agda2antt` binary, which writes it into the work directory beside the modules it generates.
  A generated `Agda2anttWork/Dump.agda` imports the target module and lists its exported names (found through `agda --interaction-json`'s `Cmd_show_module_contents_toplevel`, recursively into record and named submodules), and the macro `go` is run on them through the same protocol's `Cmd_compute_toplevel IgnoreAbstract` — under Agda's ignore-abstract mode, the only way reflection's `getDefinition` sees the bodies of `abstract` and `opaque` definitions (Homotopy.Hopf's `help`, Foundations.Structure's `a'`) instead of a postulate (AnTT has no abstract/opaque: they become ordinary transparent definitions — whatever the library proved about them without unfolding still checks; what the seal bought the library was checking cost, which AnTT pays or refuses at its step limit); the macro walks `getType`/`getDefinition` transitively through every name any definition mentions (where-helpers, lifted lambdas, with-functions, module-application copies, and the definition-level closure across imported modules) and prints one S-expression record per name with `debugPrint` (`-v agda2antt:10`).
  Names carry their internal identity (`primQNameToWord64s`) because distinct definitions print alike (every pattern lambda of a module is `M..extendedlambda0`).
- `src/` (this crate, a member of AnTT's workspace so `./devloop.sh` covers it) drives Agda
  and emits AnTT text: `syntax.rs` decodes the records, `copies.rs` turns what module
  applications copied back into the originals, `names.rs` assigns AnTT modules and
  identifiers, `emit/sig.rs` turns a type's Π-spine into an AnTT signature (level parameters
  hoisted to the prenex `{ℓ…}` group; an Agda implicit stays implicit only where AnTT's
  determinedness check will accept it, otherwise it becomes explicit), `emit/term.rs` and
  `emit/cubical.rs` translate terms (the interval-expression fillers, cofibrations, systems read
  off face clauses, the `transp`/`hcomp`/`hfill`/`comp` idioms), `emit/decl.rs`
  declarations (clauses, copattern groups as record literals, data types with path constructors
  in the explicit extension form, records), `emit/mod.rs` modules (dependency order, lines
  `from L.X use …` from the names actually referenced), `emit/modules.rs` which named modules become modules, `antt_library.rs` the name `L` of the AnTT library, `tree.rs` the `mod` lines, `residue.rs` the worklist.

## Commands

All Agda runs belong on a large machine (loading the cubical interfaces takes gigabytes).
For example:

    # a WRITABLE copy of the library's sources (the image's, /nix/store/…-cubical-0.9, is
    # read-only; regen.sh makes such a copy in its work directory):
    mkdir -p /tmp/a2a/cubical-0.9
    cp -r /nix/store/…-cubical-0.9/Cubical /nix/store/…-cubical-0.9/cubical.agda-lib /tmp/a2a/cubical-0.9/
    chmod -R u+w /tmp/a2a/cubical-0.9
    CUB=/tmp/a2a/cubical-0.9/cubical.agda-lib
    agda2antt port --library $CUB --work /tmp/a2a --out TREE/src \
        Cubical.Foundations.Prelude Cubical.Foundations.GroupoidLaws Cubical.HITs.S1.Base
    agda2antt residue --root TREE --antt target/release/antt --work /tmp/a2a
    agda2antt prune --root TREE --antt target/release/antt
    # (TREE: a folder with an antt-project.json and the hand-written modules; regen.sh makes WORK/tree)

`--library` names the .agda-lib file of the library being translated.
It is given again for every other library that a root module, or anything it imports, belongs to, such as one the first depends on: Agda is handed a libraries file that names exactly these, in place of the user's own.
`emit` run apart from `dump` wants the same `--library` options as the `dump` had.
The tool generates three Agda modules, `Agda2anttWork.Probe`, `Agda2anttWork.Dump` and `Agda2anttWork.Quote` (its copy of `agda/Agda2Antt.agda`).
A library is not expected to use that name space; one that has a module of one of those names is refused with an error that says so.
The three depend on the libraries by the names the `.agda-lib` files give, and Agda module names are resolved to source files under their `include:` directories.
`--agda-flags "FLAGS"` gives the flags those three modules are checked under, for a library that is not the cubical one.
The default is `--cubical --guardedness -WnoUnsupportedIndexedMatch`; on a library whose modules do not set `--cubical-compatible` it fails with Agda's CoInfectiveImport error naming that flag, which `--cubical` implies.
Agda checks the flags of a module against those of the modules it imports.
An infective option (`--cubical`, `--guardedness`) must be set by every module that imports one that sets it, so the flags must include each infective option the library's modules use.
A coinfective option (`--safe`, `--without-K`, `--level-universe`) must be set by every module that a module setting it imports, so the flags may include one only if all the library's modules set it.
`--safe` is never possible, because `Agda2Antt.agda` uses TERMINATING pragmas.
A library's own `flags:` line is not the right value in general: the cubical library's has `--safe`.
Four flags are REFUSED in `--agda-flags`: `--cohesion`, `--flat-split`, `--polarity` and `--guarded`.
Under them Agda takes marks on binders that its reflection does not show (`@♭`, `@++`, `@tick`), so no dump would have them, and a translation would leave them out without a word.
All four are infective, so a library that sets one anywhere in a root's closure cannot be dumped without it.
`--erased-cubical` is refused too: when a module under it imports a `--cubical` module, Agda treats every name of that module as erased, and the dump would mark its constructors erased. Use `--cubical`; such a module imports both kinds.
`emit` cannot tell under which flags a dump was made.
`emit` and `port` require `--out`, and `residue` and `prune` require `--root`.
The folder above `--out SRC`, which is `--root`'s TREE, must hold the `antt-project.json` that names SRC as its library's `src`: `emit`, `port` and `prune` take the AnTT library's name from it, because every path that they write in a header begins with that name (`from cubical.Cubical.Foundations.Prelude use …`).
They look for it first, so `port` tells of a missing file before it runs Agda.
A hand-written override begins its `use` paths with that name too.
`--header-note "TEXT"` is what each generated module says, under its first line and after the libraries' names, of how to regenerate it (default "Do not edit by hand: regenerate."); `port/cubical/regen.sh` passes the port's own sentence about regeneration, pruning and the residue tables.
`--support MODULE` (default `Cubical.Core.Everything`) names the hand-written AnTT module that generated modules import the path types and interval fillers from; a library that uses none of them never imports it.
An argument's place, Agda's `_`, is written `◌` in a name. The converter writes those names itself (`◌≡◌`, `PathP`, `Path`, `Σ`, `rev`, `meet`, `join` and the rest), bare, with a line `from cubical.Cubical.Core.Everything use …` naming them.
AnTT reads a bare name as something nearer where there is one: a declaration of the same spelling in the module itself, a field of that spelling inside its record's declaration, or a local that could not be renamed (a hidden argument's label).
There the converter writes the support module's name qualified (`Cubical⋅Core⋅Everything.meet`, through the module's alias: see "Qualified names" below).
A name that the module declares itself is also left out of the `use` line.
AnTT's built-in `Unit` and `tt`, which the converter writes for Agda's unit type, become `Prim.Unit` and `Prim.tt` in the same places.

Every Agda run is given `--no-forcing` on its command line.
With Agda's forcing analysis on, a clause that matches a constructor whose type's indices determine some of its arguments is stored with those arguments as dot patterns and the match moved onto the index: for `tag : (a : A) → B → Tag a`, the clause `untag (tag a b) = b` is stored as `untag {a} (tag .a b) = b`.
The emitter then prints a pattern at the index, which AnTT refuses in some shapes (`docs/elaborator/matches/` §7 lists them), or prints `_` where the variable was bound and then uses the variable, which AnTT reports as not in scope.
Agda decides which arguments are forced where a data type is checked, so the flag must reach the library's own modules: hence the command line, not a pragma of the generated modules.
Agda checks a library module again when its interface file was written without the flag, and writes the new one beside the library's sources, so the library must lie where Agda can write.
Given a read-only library the tool stops with Agda's "permission denied" on an interface file or on the library's `_build` directory, and says that a writable copy is wanted.
Keep a copy of a library for agda2antt if it is also checked with plain `agda`: each kind of run checks the whole library again after the other.
`port/cubical/regen.sh` makes such a copy of the image's library in its work directory (11 MB of sources; checking the 40 roots' closure there adds about a minute to the first run).

`port` = `dump` (run Agda; `--work`/dumps/M.dump, a few seconds per root module) then
`emit` (write every module in the closure of the roots; always pass all roots in ONE
invocation — the output is the closure of what is given). `residue` runs `antt report` on
every module under the tree and writes `<work>/residue/<Module>.tsv` (declaration, status,
AnTT's first message or the translator's reason) and `<work>/residue/SUMMARY.md` (admitted /
rejected / holes / blocked per module) — into the work directory, never the
tree. `prune` then keeps only the admitted declarations (below). `port/cubical/regen.sh` runs
all three in a tree of its own, then `antt fmt` over it. `--explicit-implicits` demotes every implicit (zero-risk mode).

`--qualified-labels` (`emit` and `port`) writes every record field's label with its record's module and name before it, parts joined by `-` (`Data-Pair-Pair-fst`): in the record's declaration, in record literals, at projections and copatterns, and in `emit-names.tsv`.
It is for tools that read the emitted text without types, and so need a label alone to say which record it belongs to (and with the record, the field's position).
AnTT itself finds a label through the record's type, so it does not need the flag.
Without the flag a label is the field's own name (`fst`).
A hand-written module that names a generated record's fields must spell them as the generated modules it is checked with do: with the record's module and name if those were emitted with the flag.
Two fields can still get one spelling: the label does not mark where the file's module ends (a record `C` of a file `A/B.agda` and a record `C` of a module `B` in `A.agda` both give `A-B-C`), and a `-` inside an Agda name is written like a module's dot.
The run then names the spelling and the fields on stderr and in `emit-summary.txt`.

`emit`, and so `port`, says on stderr in one line how long reading the dumps and each pass before emission took.

Without `--own` a dump is the whole closure of its root: the root module's exported names and every definition reachable from them, in whatever module it lives.
Roots are dumped one after another, no Agda process serves two of them, and `emit` merges any number of dump files by name (a definition met in several dumps is kept once, the copy from the first file on the command line), so a closure too large for one Agda process can be dumped as several smaller roots and emitted together: the largest single root's closure is then the most that one process holds.
`dump` never clears `WORK/dumps`, so `WORK/dumps/*.dump` also takes in the dumps of earlier runs there; the order of the dump files decides the order of declarations inside an emitted module, not what anything means; all dumps of one emission must come from the same sources and the same Agda; two `dump` commands at once on one `--work` overwrite each other's generated modules.
`dump --own M…` (also `port --own`) cuts each root's dump at its own file: only definitions declared in that file are rendered and followed (a file is told by the module part of Agda's name id, its second word, which every name declared in it shares, its private, where-bound and with-functions and its pattern-matching λs included, and the names that a module application copies into it); a name of another file is neither rendered nor followed, its definition being left to that file's own dump, so EVERY file of the closure must then be dumped, the built-in modules too, and all the dump files emitted together (`--closure`, below, does that by itself; with or without it the command ends by naming the names that no dump holds). A file can be missing from what is emitted in three ways: (1) `dump --own` over fewer files than the closure has; (2) `port --own` without `--closure`, likewise; (3) a separate `emit` over the dumps that a `--closure` run left when one file failed to dump (the run ends with a failing status and `port` itself then emits nothing, but the other files' dumps stay in the work directory). Where a file is missing, a name it declares comes out as a hole ("not in the dump", "constructor … of an undumped type"): in particular a constructor or field with no entry of its own is known to the emitter only through a type of its own file, not through a module application's copy in another file that lists it, whose number of parameters once gave a wrong value in clean text (`fixtures/ownership`).
What it is for: a closure too large for one Agda process is dumped file by file. Measured on `Cubical.Homotopy.Hopf`, one of the larger of the cubical port's forty roots: the whole closure, 589 definitions, peaks at 2.1 GB; the root's own 133 definitions at 0.8 GB; 43 of the 51 files of that closure, each dumped with `--own` from all its exported names (what `--whole-files` does) in turn in one command, peak at 0.9 GB and take 2 min 45 s in place of twenty seconds (the other eight, seven of Agda's built-in and primitive files and `Cubical.Core.Primitives`, took a second each in another run); every record of the whole dump is, byte for byte, in the bounded dump of the file it belongs to. On that root, and on a chain of 84 modules (a plain load of its last module: 0.3 GB; its whole-closure walk: over 17 GB), it is the walk that costs the memory, not the loading.
A root that re-exports other files of its own name space (`Cubical.Data.Nat` re-exporting `Cubical.Data.Nat.Base`) keeps those files' definitions too, since their names print with the root's name in front; they are then also in those files' own dumps, and `emit` keeps one copy.
With `--closure` the command follows the references itself: after each file's dump it reads which names of other files the dumped definitions mention and which of the root's exported names belong to other files (re-exports; a name's file is found as `emit` finds it, so every library must be given with `--library`), and dumps those files in turn, one process after another, until nothing more is asked.
A file reached so is dumped BY NEED: its walk starts from the exported names that are asked of it (the name itself if Agda lists it, as it does a constructor `D.c` and a field `R.f`; else the longest listed name it lies under), not from everything it exports, so the dumps together hold the root's closure by definitions, file by file, and more only where one of the fallbacks below is taken: a root that needs two small lemmas of a file does not render their heavy neighbor. When a later dump asks more of a file it is dumped again from all that its dump was made from and all that is asked. Two fallbacks bring all of a file's exported names: a name is asked that no exported name leads to by its spelling (a pattern-matching λ of the file that another file's term holds: on `Cubical.Homotopy.Hopf` two files of 51 were so, and brought 115 definitions more than the whole dump's 589); or the exported name that fits a name's spelling did not bring it. If the walk from all the exported names then fails (for memory, say), the file is not counted as failed: its dump from the names that fit stands or is made, and what that does not bring is given up and named in the closing line (each later run tries the wide walk once more). `--whole-files` does so for every file (the closure by files: every exported definition of every file reached). The roots given on the command line are dumped from all their exported names; with one root, `--seed NAME` (repeatable) starts its walk from the named exports only.
Measured: `Cubical.Homotopy.Hopf` by need: 51 files, 68 runs of the walk (17 of them for a file dumped again as more was asked), 1 min 57 s, peak 0.8 GB, every record of the whole dump present; the same command again: nothing to dump, a tenth of a second. A file of 57 lines whose own dump wants more than 12 GB (for one lemma's with-function: what reflection hands back for it; whether Agda's own stored term is as large was not measured): from two of its small lemmas, by need: 11 files, 4 s, 0.1 GB.
A closure run can be TAKEN UP AGAIN: every dump says in its first line what it was made from, and a file whose dump is already in `WORK/dumps` is read, not dumped again, unless it lacks a name that is asked of it, it was made from some exported names where all are wanted (a root, `--whole-files`), it is cut short (its records must parse and their number match the walk's own count), its own source is newer, an agda2antt older than `(principal K)` made it, or it is a `--seed` root's made from other names; `--again` dumps the roots again all the same. A dump that is made again starts from what the old one says it was made from (also where the old one is not used), so it keeps what it held. So after a file has failed, say for memory, the same command with a larger heap for Agda (`GHCRTS`, or a wrapper given with `--agda`) dumps only what is missing and what only the failed files lead to. Only a file's own source is compared with its dump: nothing compares a dump with the files it imports, the Agda flags, the Agda version or this tool's version: after a change to any of those, empty `WORK/dumps` or give another `--work`.
A file that cannot be dumped does not end the run: the others are dumped and the run ends with the list and a failing status. Each such file's message says how Agda ended (under the interaction protocol Agda exits with status 0 after an error it displays), Agda's own last words, how many records had arrived and the last one's name; the records that had arrived are kept in `WORK/dumps/M.partial` (removed by the next dump of `M` that goes through). Agda was then on what the walk takes next: usually the first name in the last record that is of the same file and has no record in the `.partial`; dumping the file from one exported name at a time (`dump --own --seed NAME M`) finds the heavy one for certain. A name whose file is under no `--library` is said to be in no dump. The run's last line counts the files, the runs of the walk and the definitions of the closure and, from the dump files themselves, names every name that a dump mentions and no dump holds.
A name that two data types of a root export (a shared constructor name) is ambiguous to `quote` and is no seed; the run says which. Any other seed that Agda will not take (a generalizable variable; once, a prefix operator `-_` beside an infix `_-_`, which Agda could not parse after `quote M.`) is dropped with Agda's message, at the cost of one more Agda run each, up to 24 for a root. A dropped seed's definition is dumped all the same if another definition of its file mentions it, and is otherwise in no dump of that file.
`--only MODULE` (repeatable) is read by `emit` and `port` alone and restricts which files' modules are WRITTEN: every dump is still read and merged, a written module still imports the ones that were not, and `emit-summary.txt`, `emit-names.tsv` and `emit-units.tsv` then hold the written modules' lines alone. The other commands refuse it.

## The name table and the value sampler

Two things serve a check that a converted library COMPUTES what Agda computes, by comparing Agda's value of a closed term with AnTT's value of its translation; neither changes what is emitted.
`values.py` runs that check over every first-order function of a converted library in one command.
A clean run says little beyond the functions sampled: on the cubical port they are 31 of about 2,500, and no value check reads a type.

### emit-names.tsv

`emit` and `port` write `emit-names.tsv` into the work directory, beside `emit-summary.txt`: one line for each Agda name of each emitted module, seven tab-separated columns and no header, in the same order on every run.
The columns: the Agda qualified name as the dump prints it; the AnTT module in which other files find it; the AnTT identifier; the kind; the state; the tags; and for a field how AnTT projects it (`.fun`, or `.Module-Record-fun` with `--qualified-labels`; else `-`).
The AnTT module and identifier together are the key of every row but a record constructor's, whose identifier is `-`.
The Agda name is not: where-bound names of different parents print alike in Agda (`M._.go`) and get different identifiers (`go`, `go₁`).
Names of the support module (`Cubical.Core.Everything`, hand-written) have no row, and neither have the copies that a module application makes, which the copies pass replaces by their originals before names are given.

The kind is `function`, `data`, `constructor`, `record`, `field`, `postulate`, `primitive`, or `record-constructor`: AnTT's records have no constructor, so that row's identifier is `-`.

The state says what became of the declaration that holds the name; a constructor's is its data type's, a field's its record's.
- `whole`: emitted in full.
- `hole`: emitted with a hole somewhere in it.
- `override`: a hand-written override stands in its place.
- `inline`: written where it is used, so nothing was left out: one of Agda's pattern-matching λs (`….extendedlambdaN`; it may also be folded into a helper), a face function, an interval-valued helper or a Level-valued function (AnTT has no definitions of those kinds).
- `skipped`: anything else for which no declaration was made: an override's `-- drops:` line names it, or it is one of Agda's own generalization records, their constructors and fields.
- `pruned`: written by `prune --work WORK` afterward (the quick start's `prune` has no `--work` and marks nothing), for the names whose declaration block is no longer in the tree (`emit-units.tsv` beside the table names, line for line, the module that declares each name and the block that holds it).

The tags name the rewritings that the declaration went through, joined by commas, or `-` (`Emitter::fired` in `src/emit`; a tag fired in a rendering that was abandoned does not count):
- `case-tree`: the clauses written are the leaves of Agda's case tree and not Agda's own first-match list (`cover.rs`): a catch-all clause is specialized to each constructor, and a copattern definition gets one prefix per case, which can change what a projection of it computes to at a neutral argument; sometimes the clauses are only regrouped by constructor and compute as before.
- `short-clause`: the clauses were evened out upward: a trailing constructor pattern, or an absurd clause's absurd pattern, kept the longer clauses from moving their extra arguments to the right-hand side, so a clause with a body kept its trailing variable patterns, or, where it bound fewer arguments than the others, got a fresh variable for each argument it did not bind and its right-hand side is applied to those (`f p̄ = e` written `f p̄ x = e x`).
- `written-out`: a call of the function itself that passed the matched argument but not every argument the function's clauses bind (as far as its declared type's binders go) was given the rest, `λ x. f ā x` for the stored `f ā`. Done only where AnTT may make the function's match by index equations (the converter is not sure that it does not), since there AnTT refuses a recursive call with arguments left off.
- `record-pattern`: a clause matched on a (nominal) record's constructor, and the pattern is written as one variable whose fields the body projects.
- `split`: a function of a pair-typed argument defined through a helper that takes the components.
- `pointwise`: a path-valued function defined through a helper with the interval variable moved in front.
- `copattern-where`: a definition by copatterns written as a record of values named in a `where` block.
- `folded-λ`: a pattern-matching λ written as a named helper (`f-λ₀`).
- `uncurried`, `with-reordered`, `calls-passed-in`: a with-function (or, for `uncurried` and `calls-passed-in`, a where-helper) whose record arguments were taken apart, whose arguments were re-ordered, or whose calls of the function it belongs to are passed to it as extra arguments. Its argument list differs from Agda's.
- `filler`: a De Morgan interval term (`~ i`, `i ∧ j`, `i ∨ j`) written through the support module's `rev`, meets, joins and squares.
- `glue`: a `Glue`, `unglue` or `glue` written as `V`, `vproj` or `vin`.
- `truncation`: a truncation's data declaration written with a hub and a spoke, or a function that matches on such a type, or on a type with an infinitary constructor, written as one `elim`.
- `override`, `hole`: as the state.
What the passes before emission do otherwise (the copies pass, the arguments `params.rs` writes back) leaves no trace in the table; `emit-summary.txt` has their lines.

If an Agda name has a space, a tab or a line break in it, the modules are written and the two tables are not, with an error that names it; none should exist.

### agda2antt sample

`agda2antt sample --library L.agda-lib --work WORK --terms TERMS.json --out VALUES.json [--seconds N]` asks Agda for the normal form of each closed term of a list.
TERMS.json is a list of objects of which it reads `id`, `agda_imports` (modules to import, nothing opened) and `agda` (the term, every name fully qualified).
VALUES.json is an object keyed by `id`: `{"status": "ok", "value": TREE, "term": the text as given}`, or status `error` (Agda refused the term, or its normal form is not a tree of constructors: the reason says what it holds) or `not evaluated` (no answer within N seconds, 60 unless given, or Agda ended) with the reason under `error`; and `_meta` (Agda's version; the first `--library`'s name, how many source files it has and a hash of them; a hash of the list; the mode; the seconds allowed).
TREE is prefix application with parentheses, a constructor by its module and name as Agda's source spells it (`Cubical.Data.Int.Base.negsuc 1`), a natural number as a decimal numeral.
Only VISIBLE arguments are written: two values that differ in a hidden or an instance argument read alike.
The values come from reflection's `normalise`, through the macro `value` of `agda/Agda2Antt.agda` and `Cmd_compute_toplevel IgnoreAbstract` (the interaction command that `dump` uses, under which abstract definitions unfold), one term at a time; none of the converter's passes has a part in them, though the reader of Agda's records is the one that reads the dumps.
All the terms' imports go into one module: a term that Agda refuses is an error of that term alone, but where one import cannot be found or checked that module does not load, and every term not yet evaluated (all of them, when it is the first load) is an error saying so.
Agda runs on a COPY of the library's directory under the work directory, so the library that was given is never written to; the work directory must lie outside it.

With `--first-order DUMP…` in place of `--terms` the list is made first: every function in the dumps whose type goes from plain data (ℕ, Bool, the library's ℤ) to plain data, all arguments visible, and that Agda's source can name (not one of an anonymous module or a where block, not a with-function, not one whose name holds `-rewrite`, which is how Agda names the functions a rewrite makes), applied to every tuple of small values (ℕ 0 1 2 5; ℤ 0 1 3 -1 -3; both Booleans; at most the first 125 tuples of one function), written as TERMS.json beside VALUES.json with the Agda text and, from the table that `--names WORK/emit-names.tsv` gives, the AnTT text (`antt`, `antt_type`, and in `antt_imports` the modules whose names it writes, each under its path with `⋅` for the dots) and the function's tags (`paths`).

## The port tree

`port/cubical/` is its own library (`antt-project.json`, one library `cubical`): a second
tree cannot import `lib/` today, so `src/Cubical/Core/Everything.antt` — hand-written, like any
module under `src/` whose first line is not the generated header `-- <Module>: generated by
tools/agda2antt …`; `prune` rewrites only files with that header — restates the path
vocabulary under Agda's names (`PathP`, `Path`,
`◌≡◌`, `Σ`) and defines the strict-boundary interval fillers the translator writes where
Agda applies a line to a De Morgan expression: `rev L i` for `L (~ i)`, `meet L i j` for
`L (i ∧ j)`, `join L i j` for `L (i ∨ j)` (each an `hcom` whose faces are exactly the
expression's faces at the endpoints of its variables), for an expression in two variables with
a negation inside — `L (~ i ∧ j)`, `L (~ i ∧ ~ j)`, `L (~ i ∨ j)`, `L (~ i ∨ ~ j)` —
`meet_n`/`meet_nn`/`join_n`/`join_nn L i j`, one `hcom` along a fresh direction whose four tubes
contract each face's own one-variable rendering to `L 0`, so that all four faces are strict too
(any other expression gets that construction spelled out inline by the translator,
emit/cubical.rs `square`: in two variables with the same one-variable contractions; in three or
more with each face's rendering one variable down contracted along the fresh direction — for a
two-variable face by the module's stage versions of those fillers, `meet_ns`/`meet_nns`/
`join_ns`/`join_nns`, the same `hcom` stopped at the stage, and `kmeet`/`kjoin` for
`meet`/`join`, which need one layer more because `meet` stopped part-way has `conn L a j`
where `meet L j a` is wanted, whose own faces are again the one-variable contractions; for a
larger face by its own inline `hcom` stopped at the stage — so that adjacent tubes agree on
their shared edge; composing the one-variable fillers instead, `rev (λ l. meet L l j) i`, would leave the
inner variables' faces as compositions of constant lines — `L (~ i ∧ j)` at `j = 0` would be
`rev (λ _. L 0) i`, not `L 0`), and `rev_p`/`meet_p`/`join_p` (`meet_np` …) over a line of types for dependent lines (a `com`
along the universe-level filler's own filler). What the fillers cannot recover is De Morgan's
*equational theory between different expressions* — `rev (λ _. x) i` is not `x`, `rev` is
not an involution, `f (meet L i j)` is not `meet (f ∘ L) i j` — and that, not the
boundaries, is where the library's proofs fail to check after translation (GroupoidLaws most
of all). Those declarations are the **residue**, repaired by hand through overrides.

Everything else under `src/` was generated. `regen.sh` writes a new tree into its work directory and leaves `src/` alone.
`port/cubical/SPELLINGS.tsv` has a row for each name, and each part of a module's name, that the port spells otherwise than
the converter would: the converter's spelling (behind its module's name as the port spells it, if the row is for that module alone), a tab, the port's. `emit` reads the file that lies beside `overrides/`. Hand repairs go in
`port/cubical/overrides/<Dotted.Module>/<name>.antt`, both as the port spells them: the complete replacement text of one
declaration (signature and body, plus private helpers), spliced as written (its `use` lines
lifted out, the blank line after them dropped) in place of the
generated declaration. The folder and the `use` lines name modules as other files write them, `F.S` and `F`, never `F.Defs`.
So `x` of a named module is `F.S/x.antt`, or `F/S-x.antt` if the module keeps its dashes; in the other place it is reported as stale.
An override in `F.S` has a `use` line for what it takes from `F`, and one in `F` has `use L.F.S` if it writes `S.x`.

**What is committed, and what is not**: the committed tree holds only what AnTT admits. `regen.sh` generates every module in
full, writes the residue tables (`agda2antt residue`: per module, each declaration AnTT did
not admit with AnTT's reason and the generated signature, plus `SUMMARY.md`) into its work
directory, and then `agda2antt prune` drops every
declaration block AnTT did not admit (each block opens with a `-- @generated <name>` marker
line), rewrites each module's `use` lines to what its surviving blocks still mention (a name stays in
a list `from L.M use …` only if some kept block spells it, a line `use L.M as A` only if one refers to `A.`
qualified — an override spliced for a declaration AnTT then drops leaves no lines behind),
leaves out of the tree any module with no declaration left (together with every `use` of it in the other
generated modules; a hand-written module that uses it makes prune stop with an error),
and writes the `mod` lines anew (`tree.rs`), so every
module under `port/cubical/src/` is admitted in full and declares something, or holds `mod`, `pub use` and `pub from` lines alone — which is what the
port gate (`crates/antt/tests/port_gate.rs`) asserts, the same shape as `lib/`'s library gate.
A module left out has its dropped declarations in the residue like any other, with their causes.
The residue is the repair worklist; it is never in the repository.

## Translation rules (as built)

- Levels: every `Level`-typed Π binder of a signature, wherever it stands there, becomes a level parameter; `Set ℓ`
  is `Type ℓ`; `lzero/lsuc/⊔` are `0`/`+ 1`/`⊔`; a Level-valued DEFINITION (the library's
  `ℓ' : Level ; ℓ' = _` naming an inferred level in a where block, or `ℓ* = ℓ-maxList (…)`) is
  unfolded and read as a level expression where used, and not emitted. `Setω` and
  `Prop`: holes. `SSet`, and every other sort that reflection does not show, is `_`, which AnTT
  refuses where it was tried (`CannotInfer`, `ExpectedType`).
- WHAT HAS NO PLACE IN ANTT'S TEXT IS A HOLE: it is not left out
  (`fixtures/left-out`, `fixtures/left-out-cubical`). The hole stands in the declaration, in place of
  a type, and the reason stands above the declaration and in `residue`'s table. AnTT admits no
  declaration with a hole in a type, with or without `--allow-holes`
  (`docs/elaborator/s5-metavariables.md` §5.7; `fixtures/surface/reject/holes/HoleAs*`), and nothing
  that depends on one. (In a definition's BODY it is an ordinary hole: under `--allow-holes`,
  `T = ?` for `T = .ℕ → ℕ` is admitted by its signature, and does not compute.) The names that the
  declaration declares stay declared, so a module that imports them keeps its other declarations. A
  hand-written override can supply what stands for the hole ("The port tree").
  - A universe level as a data type's index, `data OnlyZero : Level → Set`; as a constructor's
    argument, `e2 : (ℓ : Level) → E2`; as a record's field.
  - A data type that stands, inside its own declaration, at other levels than its own level
    parameters in their order, `d : D lzero → D ℓ`: AnTT's data types take no level argument there.
    The same level written otherwise, `ℓ ⊔ ℓ`, counts as another.
  - A binder or a field that the dump shows as irrelevant (`.`) or erased (`@0`): in a signature,
    inside a type, in a definition's body. An erased constructor. An erased record, `record @0 R`.
    The one exception is a binder whose type is `IsOne φ`, whatever its mark: such a proof is
    irrelevant in Agda and never written in AnTT.
    Under `--erasure` Agda itself marks a data type's parameters erased in its constructors' types.
    Those are no marks of the source's, and they do not count.
    Under `--erase-record-parameters` it marks a record's parameters erased in every definition of
    the record's module. Those do count: such a definition is a hole with no mark in its source.
    THE STANDARD LIBRARY's `Data.Irrelevant.Irrelevant` has an irrelevant field, and its `⊥` is
    defined from that record. So `⊥`, `¬_`, `Dec` and what stands on them are not checked until an
    override stands for it. Two lines in
    `overrides/Data.Empty/⊥.antt`, `⊥ : Type 0` and `⊥ = Empty`, bring `⊥` and what falls with it
    back. Both types are empty; a proof that needs two elements of `⊥` to be equal by definition no
    longer checks. A function with a dotted argument, such as `⊥-elim-irr`, wants an override of
    its own, which keeps the binder.
  - A constructor, of a data type or of a record, for which the dumps have no entry. (No dump of
    Agda's lacks one.)

  NOT SEEN, because reflection does not show it:
  - SHAPE IRRELEVANCE, `..(x : A) → B`, `@shirr`, `@shape-irrelevant`, on a binder or a field.
    Agda 2.8.0 needs no flag for it, and reflection shows the binder as an ordinary one. It IS left
    out without a word, and AnTT admits the rest: with `hyp : (..ℕ → ℕ) → ℕ` Agda refuses
    `hyp (λ x → x)`, and AnTT admits it over the converter's text. A KNOWN GAP.
  - Cohesion, polarity and ticks: their flags are refused ("Commands").
  - That a DEFINITION is itself irrelevant or erased, `.x : ℕ`, `@0 er : ℕ`. It is printed as an
    ordinary one. (`data @0 D` has erased constructors, which the dump shows; one with no
    constructor is printed as an ordinary empty type.)

  KNOWN TO BREAK:
  - `emit` overflows its stack on `Set (HasLev.lev r)`, a level that is a field of a record value.
    Nothing was changed for it, and it has not been run again.

  What else Agda knows of a declaration and no dump shows, AnTT decides for itself.
  It makes these checks itself, and refuses what fails them, where Agda's were switched off:
  termination (`TERMINATING`), coverage (`NON_COVERING`), positivity (`NO_POSITIVITY_CHECK`),
  universes (`NO_UNIVERSE_CHECK`, `--type-in-type`, `--cumulativity`), a match that needs K.
  An equation that holds by a `REWRITE` rule is refused. An unsolved metavariable is a postulate, so a hole.
  A record that mentions itself, `coinductive` or `inductive`, is refused: AnTT's records are not recursive.
  `no-eta-equality`, `abstract` and `opaque` are not carried: AnTT has more equations there, none fewer.
- A call that stands SEVERAL TIMES in one clause's right-hand side is printed once, bound by AnTT's
  `let` at the top of that right-hand side, and each copy becomes the bound name with what
  followed the call there (a projection, further arguments) (`src/emit/share.rs`):
  `both x y = let r = spread … in plus (plus r.fst r.snd) (plus r.snd r.fst)`.
  (The converter brackets every projection's head, `(r).fst`. The examples on these pages leave such brackets out.)
  Agda's own term has the copies: where the source takes a call's result apart by a
  destructuring `let`, Agda puts the whole call in place of every use, and AnTT then elaborates
  the call once for each copy. What is bound: an application whose head is a name and no
  constructor's (AnTT cannot give a constructor's application a type without its data type's
  parameters; nor a name that the dumps do not know, printed between `‹ ›`), with an explicit
  argument, taken up to its first projection, that prints at 60 characters or more, stands at
  least twice, holds no placeholder `_` and no hole `?` (two of those spelled alike may be two
  different terms), and has in its text no word that is the name of a binder (a λ's, a Π's or a
  Σ's; a pattern such as `(a , p)` binds every name in it) on the way to any of its copies: so
  every name in it means at each copy what it means where the `let` stands, and the copies are
  one term. The words are cut as AnTT's lexer cuts names, so a field's, a module's and an
  argument label's name are words too (`{y = e}` under a `λ y.` keeps the call where it is: that
  loses sharing and nothing else). The one that saves most text is bound first, at most eight
  for one right-hand side; the `let`'s name (`r`, `r'`, …) is no word of the right-hand side's
  text, bound there or used, and no name part of an operator that the module declares or
  mentions (`_r_`: AnTT lets no variable be spelled so; an operator that only a hand override's
  import brings is not seen, and AnTT then refuses the binder loudly). Every other term binder
  the converter writes, its one binder `r` for a record pattern and a variable Agda itself
  called `r` among them, keeps off such parts the same way (not a hidden argument's label,
  which cannot be renamed, nor the `f`, `s` and `i` that the two generated constructors of a
  rewritten truncation bind; level parameters are named apart). AnTT's `let` is
  transparent to conversion, and a recursive call under it is still a structural call. Where it
  is done: in every clause the function printer writes, those of a where-helper and of a
  with-function included. Where it is not (the copies then stay as they are, which costs AnTT
  time and nothing else): a clause whose trailing patterns the converter moves to a λ on the
  right-hand side; a call that mentions what a λ, Π or Σ of the right-hand side binds, as in
  `f = λ x y → …` (the `let`s stand at the top of the right-hand side only, never under a
  binder); the fields of a copattern definition; a call whose head is a field of a variable
  (`g .fst a b`); and, inside a right-hand side, the cubical forms and text the emitter has
  already packed (an `elim`, a written-out `let`).
- The homogeneous path type has one spelling, `◌≡◌ {ℓ} {A = T} x y`, for Agda's `x ≡ y` and the
  library's `Path T x y` alike: the support module's `Path` and `◌≡◌` are separate definitions
  with one body (and `PathP` a third, the same type at a constant family), so two spellings of
  one type are different heads to AnTT's
  conversion, and where they meet beneath a shared head its same-head comparison fails and both
  sides are normalized in full — `rec→Gpd`'s `Q→≡` compared `isSet (… → Path H x y)` (how the
  library states `isGroupoid`) with `isSet (… → x ≡ y)` past the 10 M step limit, 19.5 k
  steps spelled alike. An override's signature line follows the same spelling (it must repeat the
  generated one), and the hand overrides' texts use it throughout; a `PathP` whose family is
  syntactically constant — how Agda stores an elaborated `≡`, e.g. the hidden type argument of
  an outer `≡` — prints the same way, a dependent one as `PathP`.
- Implicits are given by name at every use (`f {ℓ} {A = X} a`); `IsOne` arguments are dropped
  (`(o : IsOne φ) →` is `[ φ ] →`), and a partial element Agda writes as a λ or pattern λ over
  the proof (`λ { _ → u }`) is a system on the cofibration's faces, or the bare `u` when the
  cofibration is true (`extend i1 λ { _ → u }` → `extend' 1 u`), also when the function applied
  is a variable whose type is known; a system standing as an argument is parenthesized; `I` is
  `𝕀`, `i0/i1` are `0/1`, and an interval expression Agda stored unreduced at constants
  (`~ i0` under a substituted corner of a `Cube` type) is the endpoint it simplifies to.
- `primHComp u a` → `hcom 0 1 a [ faces ]` with the faces read off the lifted system's face
  clauses (`i0`/`i1` patterns at interval positions, conjunction over several); `primComp` →
  `com`; Core's `hfill`/`fill` by name → `hcom 0 i`/`com 0 i`; `primTransp (λ j → T) φ a` by
  the Cartesian idiom table (φ = i0 → `coe 0 1`; `T[i ∨ j]`, φ = i → `coe i 1`; `T[i ∧ j]`,
  φ = ~i → `coe 0 i`; `T[i ∧ ~j]`, φ = ~i → `coe i 0`; `T[i ∨ ~j]`, φ = i → `coe 1 i`; constant
  line → `coe x 1`/`coe 0 x`; φ = i1 → the argument itself, whatever the family; anything else
  a hole).
- `Σ A (λ x → B)` → `(x : A) × B` (nested binary, never flattened), `_,_` → tuples, `fst/snd` →
  `.0/.1`; records → nominal records, constructor applications → literals (an application short of its fields — `lift` passed
  as a function — is η-expanded over them: `λ lower. record { lower = lower }`), copattern clause
  groups → a record literal over a `where` block of per-field definitions (below); a
  record-constructor pattern binds one variable read through
  projections; a projection applied to a constructor term is its field (`fst (a , b)` is `a` —
  Agda keeps such redexes in stored types, AnTT cannot project a bare tuple literal). An
  argument of Σ type that Agda matches by constructor patterns INSIDE the pair
  (`c2t (base , base)`, `c2t (loop i , base)`) moves onto a helper taking the two components as
  separate arguments — `abbrev f-split : Γ → (a : A) → (b : B a) → Δ[(a , b)] → R[(a , b)]`, not `pub`,
  with the clauses, and `f γ x δ = f-split γ x.0 x.1 δ` — since AnTT binds a tuple
  pattern's components as variables and splits only whole arguments (Σ's η makes the two the
  same function; the Σ type is read off the signature, through definitions that unfold to it by
  one clause of variable or record patterns, such as `_×_` or `_→∙_`; nested pairs split again; tuple patterns whose leaves
  are all variables stay as they are; a function RECURSIVE through such a pattern is not yet
  handled — the helper's clauses would name `f`, declared after it; `antt report` counts the
  helper as a declaration of its own).
- Data types keep their parameters/indices, but a HIDDEN index is written as an explicit one, in the
  declaration and at every use (`data Same : ∀ {n} → Shape n → Shape n → Set` is
  `data Same : (n : ℕ) → …`, used `Same n s t`): this tool
  does not yet use AnTT's implicit indices; a `PathP`/`≡`-typed constructor is unfolded to
  `(i j : 𝕀) → D p̄ [ faces ]`, a face written through a path combinator whose clauses bind only
  variables (`cong η p j`) δ-unfolded to the closed boundary grammar's term (`η (p j)`; a face
  that unfolds to a reversed line or to an `hcomp` with definitions in its tubes is still outside
  the grammar); clauses on path constructors are ordinary clauses.
- A data type's PARAMETER that is not the same wherever the type occurs in its constructors' types
  (`all : (σ : S) → Fm (σ ∷ Γ) → Fm Γ` has `Fm` at `σ ∷ Γ`) is written as an INDEX,
  and so are the parameters after it, so that the type takes its arguments in Agda's order
  (`Emitter::uniform_pars`; `fixtures/slips`, `VariedParameter`).
  Agda allows that in a constructor's arguments; AnTT refuses it (`NotASignature`).
  `data Fm (Δ Γ : Ctx) : Set` is `data Fm (Δ : Ctx) : (Γ : Ctx) → Type 0`, and each constructor binds
  `{Γ : Ctx}` first.
  A use of a constructor has nothing written at these places, in a term or in a pattern: in the dump
  a term has only the placeholder `unknown` at each parameter's place and a pattern has nothing.
  AnTT is left to infer them.
  A hidden one is written at every use of the TYPE, like any hidden index (above).
  A LEVEL that varies makes no index: AnTT writes levels in front of the binders, and no level
  argument is printed inside the declaration (`fixtures/cubical-slips`, `VariedLevel`).
  The occurrence at the other level is a hole (above).
  A type is written so only if no level stands at or after the parameter that varies and it has none
  of the holes above. Otherwise all of Agda's parameters stay parameters ("A level makes no index",
  below).
  A function over such a type that calls itself through a function-valued field is printed by
  clauses, as over any indexed type.
  What AnTT still refuses of such a type:
  - AnTT has no large indices: the type of a parameter that becomes an index has to fit the data
    type's universe (`InvalidSignature`).
    A type parameter that stands after the one that varies goes with it,
    `data PS (n : ℕ) (A : Set) : Set`, and so that declaration is refused; so are perfect trees,
    `data T (A : Set) : Set` with `T (A × A) → T A`.
  - A level makes no index. So with a level after the parameter that varies,
    `data PF (n : ℕ) {ℓ} (A : Set ℓ) : Set (lsuc ℓ)`, all of Agda's parameters stay parameters, and
    AnTT refuses the type (`NotASignature`).
    They also stay for a type that has one of the holes above: a level that varies too,
    `d : Dn lzero (suc n) → Dn ℓ n`; a level as an index or in a constructor's arguments; a marked
    binder, also inside a parameter's or a field's type, `(f : .ℕ → ℕ)`; an erased constructor.
    Under `--erasure` Agda itself marks a constructor's parameters erased; the binder that each
    constructor has for the new index is an ordinary one all the same.
    A mark on an ARGUMENT is not looked at, and the argument is printed unless it is a proof of
    `IsOne`: with `Ir : .ℕ → Set`, `e : Ir n → G n` is no bar to `G`.
    `Ir` has a hole, so AnTT does not check `G`.
  - A match on `refl` between two constructors of the type, for injectivity or for an absurd
    `v0 ≡ v1 n x` (`IndexEquationNotSolved`, `MissingCases`): AnTT derives no NoConfusion for an
    indexed family. `cong` and `subst` over the type are admitted.
  - A constructor one of whose arguments is a pattern-matching λ over a type that has the parameter,
    `w0 (λ { (tg k) → k })` (`CannotInfer`): AnTT takes a parameter from the expected type before it
    reads a constructor's arguments, but solves a hidden field only after them.
  - A pattern-matching λ over the type one of whose cases gives a field to a function whose hidden
    argument is written, `(vs x) → cnt x` (`TypeMismatch`): the argument is written with the outer
    variable, which AnTT's `elim` has refined.
  - Where a constructor's binder for the index does not come out hidden, every use of the constructor
    has an argument too few (`ConstructorArity` in a pattern): under `--explicit-implicits`, where
    one of the constructor's own fields has the parameter's name, and where the parameter has no name,
    `data A (_ : ℕ)`.
