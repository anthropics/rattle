

















































# The types of fields that `crates/antt-elab/src/matter/clauses.rs` declares
## `Beneath`
## `BinderSort`
## `FirstOpen`
## `Former`
## `KernelsRefusal`
## `NotExplicit`
## `OnlyLines`
## `Open`
## `Operator`
## `PairThatWaited`
## `PrintingMetALimit`
## `SidesThatWaited`
## `Undetermined`
## `UnnamedHypotheses`
## `UnwrittenBinder`
## `Waited`
*Made by `tools/codes-page/codes.py --write` from the declarations in the sources. `devloop.sh` fails if they differ, so do not edit it by hand.*
A binder that no text binds at the refusal's place.
A comparison had failed, so that the refusal's kind and place were known, and a limit was met while antt made the two sides ready to print: so they are not shown.
A metavariable that is not determined yet, and that a refusal is about: `?3 (the implicit argument {A} of `f`)`. (It has no line and column: some of these refusals are caught, and the check waits, so they are made in right texts too, and a line and a column are read off the whole text.)
A type that is, or waits for, a metavariable not determined yet, with what decides it (`Elab::undetermined_as_data`).
Binders that no text binds at the refusal's place, beneath which all its terms stand.
How a binder is written that is not explicit.
How to read them: `README.md`.
It holds `Option<NamedItem>`, and the report writes it as that.
It holds `Vec<NamedItem>`, and the report writes it as that.
It holds `Vec<UnwrittenBinder>`, and the report writes it as that.
One of the three sorts that may only be a binder's domain. None of them is a type.
The first thing in a term that is not determined yet (`meta::Undetermined`).
The kernel's refusal of something that a tactic built, as the tactic's own finding quotes it (`crate::tactic::KernelSaid::found`).
The names under which a refusal's terms show induction hypotheses that no pattern has named. No text names one, so a term that shows one does not paste back.
The operator of a section, where antt holds its name, `◌+◌`: a `mod _` parameter's it does not. Said as "`◌+◌`", or as "this operator".
The two sides of a comparison that had to wait, as the solver recorded them: either way round.
What a tube or a face was written under (`unify::Former`).
What alone makes a type a pretype, where that is functions from `𝕀`: the refusal then says how the type of lines is written (`elab::only_lines`).
What is said of a comparison that had to wait for a metavariable, and failed once that was solved, or when it was run again at the end of the declaration. The finding that holds this has the solver's reason alone as its own `reason`: what follows is said after a remark on the wait, each as a passage of its own.
What was compared.
| `beneath` | `Option<Box<Beneath>>` | the binders that conversion went under on its way to the pair, if one of them stands in the pair |
| `cofibrations` | `Cofibrations` | `𝔽`, the cofibrations | none |
| `com` | `Com` | a `com`, whose parts are tubes | none |
| `decided_by` | `NotYet` | the edit that decides it, or what it waits for |
| `dimension` | `bool` | whether it is a dimension |
| `extension-type` | `ExtensionType` | an extension type, whose parts are faces | none |
| `failed_within` | `u64` | the steps of the task within which the comparison had failed |
| `hcom` | `Hcom` | an `hcom`, whose parts are tubes | none |
| `holed` | `Reason` | the definitions among the terms shown that stand by their signatures alone, or do not unfold here |
| `implicit` | `Implicit` | `{x : A}` | none |
| `instance` | `Instance` | `⦃x : A⦄` | none |
| `interval` | `Interval` | `𝕀`, the interval | none |
| `introduced_at` | `crate::span::Span` | the text that it was introduced for; at a ticket, where a host built it: read it with `Span::placed` |
| `level` | `Level` | a level metavariable `introduced_at`: the text that it was introduced for; at a ticket, where a host built it: read it with `Span::placed`. | `shown_as: MetaName`; `stands_for: NotYet`; `introduced_at: crate::span::Span` |
| `levels` | `Levels` | two universe levels | `left: ShownLevel`; `right: ShownLevel` |
| `lines-into-a-subtype-with-no-faces` | `LinesIntoASubtypeWithNoFaces` | functions from `𝕀` into a subtype with no faces | none |
| `lines` | `Lines` | functions from `𝕀` | none |
| `met` | `LimitMet` | the limit, of which its own sentence is said |
| `metavariable` | `Metavariable` | a metavariable | `which: Box<Open>` |
| `name` | `NamedItem` | as antt prints the variable |
| `partial-element` | `PartialElement` | no former: a term at `[φ ∨ ψ] → A`, which is elaborated once in each branch | none |
| `proofs` | `Proofs` | `[φ]`, the proofs of a cofibration | none |
| `proofs` | `Proofs` | `[φ]`, the proofs of a cofibration | none |
| `sentence` | `NotYet` | the kernel's sentence |
| `shown_as` | `MetaName` |  |
| `shown` | `Reason` | what the metavariables that the sentence shows stand for, and which variables it shows that the text cannot name |
| `sides` | `SidesThatWaited` |  |
| `stands_for` | `StandsFor` |  |
| `subtype` | `Subtype` | a cubical subtype, whose parts are faces | none |
| `system` | `System` | a system, whose parts are faces | none |
| `universe` | `Universe` | the universe of a metavariable's solution, and the universe that it must lie in `of`: the metavariable. `level`: the level of the universe that is wanted. | `of: MetaName`; `level: ShownLevel` |
| `values` | `Values` | two terms, or two types | `left: ShownTerm`; `right: ShownTerm` |
| `waits_for` | `Option<Open>` | what it waits for, if it stands in for a term that waits for its type |
| `which` | `Open` |  |
| `whose` | `Reason` | whose the variables and unknowns are that the sentence shows and the text at the place cannot write |
| Field | Type | What it is |
| Field | Type | What it is |
| Field | Type | What it is |
| Field | Type | What it is |
| Field | Type | What it is |
| Field | Type | What it is |
| Field | Type | What it is |
| Form | Variant | What it says | Fields |
| Form | Variant | What it says | Fields |
| Form | Variant | What it says | Fields |
| Form | Variant | What it says | Fields |
| Form | Variant | What it says | Fields |
| Form | Variant | What it says | Fields |
|---|---|---|
|---|---|---|
|---|---|---|
|---|---|---|
|---|---|---|
|---|---|---|
|---|---|---|
|---|---|---|---|
|---|---|---|---|
|---|---|---|---|
|---|---|---|---|
|---|---|---|---|
|---|---|---|---|
