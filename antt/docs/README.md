# docs/ — index

`README.md` (one level up) is the entry, and `overview.md` its long form; to write AnTT, start at `primer.md`.
Everything longer is here, one topic per file.

| File | What it specifies |
|---|---|
| `primer.md` | for an agent that has never seen AnTT and is to write proofs in it. It is short and made to be searched: a first screen with the five commands and where each topic is, then what AnTT lacks, the work loop, how to find a declaration, the language, paths and propositions, pitfalls. Its snippets stand in the files of `primer/`, and `crates/antt/tests/primer.rs` fails when AnTT no longer does what the text says |
| `primer-goals.md`, `primer-language.md`, `primer-tactics.md`, `primer-pitfalls.md` | the primer's fine print, under its section numbers: §2 and §3 (holes, probes, how terms are printed, errors); §4 (the language); §4.9 and §4.10 (the tactics); §6 (pitfalls, with measurements). The same test checks them |
| `primer-cubes.md` | the cubical notation, which the primer leaves out: squares, dependent paths, higher inductive types; the same test checks it |
| `slow-checks.md` | for whoever writes AnTT proofs, when a check is slow or stops at a limit: when to stop, four looks that find the costly declaration and show where its steps go, and the questions that lead to ONE of the files under `slow-checks/`, one a cause (symptom, why, a test of one run, cures with code and their price), with `slow-checks/toys/` for the small files whose figures the pages quote |
| `kernel/theory.md` | AnTT's theory after Sterling's thesis: judgment forms, constants and equations, each with the thesis's number and page; every departure from it that we know of; how the kernel's raw terms are READ as annotated terms of that theory, and what that reading rests on. Sections 0 to 13; start here |
| `kernel/theory-data.md` | the theory, sections 14 and 17 to 23: telescopes; the annotated form of a data declaration and when it is admitted; the constants it adds; eliminators, also in saturated form; the Kan operations at data and records; what is NOT an equation; the programs that hold each row |
| `kernel/theory-universe.md` | the theory, sections 15 and 16: the equivalence structure; `coe` and `hcom` at V types and at composites, each display with the form of every letter; what `∀x` is |
| `kernel/theory-index.md` | names for the rules that stand inside a row of the theory (J0.1, L2.3, H5.2, …); the fixtures that hold each row |
| `kernel/core.md` | judgments, raw syntax, Π/records, paths, universes and levels (incl. data-type levels), what is definitional |
| `kernel/raw-terms.md` | the grammar of raw terms that every door walks a term against before it types it: four classes of variable, six of place, a row for each former, arities; the rule for text under a face that cannot hold, and what it rests on |
| `kernel/cubical.md` | interval, the cofibration logic and its theory, partial elements and subtypes, `coe`/`hcom`/`com`, the per-former rule table |
| `kernel/extension-types.md` | the n-ary extension type: formation, introduction, elimination, equations |
| `kernel/sealed.md` | abstract definitions in the kernel, after "Controlling unfolding in type theory": proposition symbols `Υ c`, sealed constants, why nothing is assumed by them, where AnTT departs from the paper |
| `kernel/universe.md` | V types and formal composite types, the kernel's equivalence structure, their `coe`/`hcom` |
| `kernel/signatures.md` | the signature language (R1–R6), positivity by grammar, the laxer-grammar counterexample |
| `kernel/eliminators.md` | what is derived from a signature: formation, eliminator, computation rules, worked instances |
| `kernel/kan-data.md` | values and Kan operations of data types (CH Figs. 3–8), `fcoe`/`tcoe`/`fcom`, the unadopted deviations, why `fcoe` cannot reduce |
| `kernel/indexed-families.md` | the indexed-families decision and its argument |
| `kernel/hits.md` | higher inductive types per CH; set quotients and truncation by W-quotient and hub-and-spokes |
