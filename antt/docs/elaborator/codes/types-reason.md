# The types of fields that `crates/antt-elab/src/matter/reason.rs` declares

*Made by `tools/codes-page/codes.py --write` from the declarations in the sources. `devloop.sh` fails if they differ, so do not edit it by hand.*

How to read them: `README.md`.

## `Clause`

One clause of a reason.

| Form | Variant | What it says | Fields |
|---|---|---|---|
| `abbreviation-with-a-line` | `AbbreviationWithALine` | Another module's `abbrev` that has an `unfolding` line and does not unfold where the refusal was made, though this module may unfold all that it waits for: a hint that may not bear. `waits_for`: the definitions that must unfold for it to unfold there, which a trial run adds to the `unfolding` line. `passed_on_by`: one of those is named through this module, so the name serves only if the module passes it on as `unfoldable`. `in_a_body`: the refusal stands in a function's body, where an `unfolding` line helps; else in a signature or a `data` or `record` declaration. | `named: NamedItem`; `waits_for: Vec<NamedItem>`; `passed_on_by: Option<NamedItem>`; `in_a_body: bool` |
| `constant-of-a-form` | `ConstantOfAForm` | a stuck constant among the refusal's terms that an `unfold … in` stands for: a hint that may not bear. `named`: the constant, or the `let` by which the terms show it. `waits_for`: the definitions that must unfold for it to compute where the refusal was made, which a trial run adds to the `unfolding` line. | `named: NamedItem`; `by_a_let: bool`; `waits_for: Vec<NamedItem>` |
| `decided-earlier` | `DecidedEarlier` | The first argument in which the two types of a mismatch differ is, in the expected one, an implicit argument that an earlier text has decided: a hint that may not bear. `by`: that text, abridged. `an_end`: that argument is an end of a path. `whole`: that text is headed by the bare name of a constructor of a block around: its whole path. | `implicit: StandsFor`; `by: Quoted`; `an_end: bool`; `whole: Option<Quoted>` |
| `do-not-unfold` | `DoNotUnfold` | The definitions that do not unfold where the refusal was made, with what to do about each sort of them: up to four hints that may not bear, one of them on proofs that `omega` found (`Elab::shut_among`). They are those among the refusal's terms; or, where its terms were not written out, those that the declaration's text has mentioned so far. `may_be_unfolded`: those that this module may unfold, in the order in which they are told. Two that read alike (one name from two modules) are told once, and both are here. `a_trial_unfolds`: the same by their whole names, in the order in which they were met: what a trial run adds to the `unfolding` line. `in_a_body`: the refusal stands in a function's body, where an `unfolding` line helps; else in a signature or a `data` or `record` declaration. `native`: operations of native extensions, which nobody can mark, by their modules. `laws`: which laws to rewrite those by, if there are any. `barred`: those that this module may not unfold, by the modules that declare them. | `may_be_unfolded: Vec<Shut>`; `a_trial_unfolds: Vec<NamedItem>`; `in_a_body: bool`; `native: Vec<OfAModule>`; `laws: Option<NativeLaws>`; `barred: Vec<OfAModule>` |
| `in-words` | `InWords` | a clause that is not converted yet | `said: NotYet` |
| `not-in-scope` | `NotInScope` | the variables that the sentence's terms show and that the text cannot name where the refusal stands | `variables: Vec<Unnamed>` |
| `of-these-kinds` | `OfTheseKinds` | What the kinds of the two types of a mismatch suggest: a hint that may not bear (`Elab::what_the_two_types_suggest`). | `kinds: Kinds` |
| `stand-by-signature` | `StandBySignature` | the definitions behind the refusal's terms that were admitted without their bodies, since they or their `mutual` blocks have holes: a hint that may not bear. `refused`: the body of one of them was refused | `definitions: Vec<NamedItem>`; `refused: bool` |
| `waits-on` | `WaitsOn` | The definition that a type, or a value, waits on, which a computation has come to: a hint that may not bear (`Elab::waits_on`). `of`: what waits on it. `a_trial_unfolds_it`: this module may unfold it, so a trial run can try. | `of: Waits`; `definition: NamedItem`; `remedy: Remedy`; `a_trial_unfolds_it: bool` |
| `what-is-shown` | `WhatIsShown` | what the metavariables that the sentence shows stand for, and where each written `_` whose value it shows got that value (`Elab::whose_blanks`). ALL of them: the words stop at four and at three, and say how many more there are. | `shown: Vec<Shown>`; `decided: Vec<Decided>` |
| `why-different` | `WhyDifferent` | why the solver answered "different": a fact that no later information can change (`Elab::because`) | `why: Box<Solvers>` |

## `Decided`

A written `_` whose value is part of what the sentence shows.

| Field | Type | What it is |
|---|---|---|
| `blank` | `Place` |  |
| `when` | `Option<Stretch>` | the text at whose check it was given its value, where that is known |

## `Edit`

Where to write by hand what a metavariable stands for.

| Form | Variant | What it says | Fields |
|---|---|---|---|
| `blank` | `Blank` | the term for that `_` | none |
| `field` | `Field` | `{field = …}` at that constructor | `field: NamedItem`; `constructor: NamedItem` |
| `implicit` | `Implicit` | `{binder = …}` at that `head` | `binder: NamedItem`; `head: NamedItem` |

## `Kinds`

The kinds of the type that a term has and of the one that is expected of it (`Clause::OfTheseKinds`).

| Form | Variant | What it says | Fields |
|---|---|---|---|
| `a-fact-about-numbers` | `AFactAboutNumbers` | An order between native numbers is expected; or an equation with a variable, where it or the term's own has an operation on them at an end; or `⊥`, of a term that proves an order or such an equation. `an_equation_for_none`: the term proves an equation, and none is expected. | `an_equation_for_none: bool` |
| `a-function-for-none` | `AFunctionForNone` | the term has a function type, and none is expected | none |
| `a-path-and-an-id` | `APathAndAnId` | one of the two is a path type, and the other the prelude's `Id` | none |
| `a-proof-of-an-equation-for-none` | `AProofOfAnEquationForNone` | the term has a path type, and no extension type is expected | none |
| `arithmetic-in-an-index` | `ArithmeticInAnIndex` | as printed, the two are of one data type, not a built-in one, and first differ at an index where an operation on native numbers has a variable in it | none |
| `no-function-for-a-function` | `NoFunctionForAFunction` | a function type is expected, and the term's type is none | none |
| `no-proof-for-an-equation` | `NoProofForAnEquation` | a path type is expected, and the term's type is no extension type | none |

## `LevelShown`

A level metavariable that a sentence shows.

| Field | Type | What it is |
|---|---|---|
| `shown_as` | `MetaName` |  |
| `solved_to` | `Option<ShownLevel>` | it has been solved since, to a compound level, and a text that is printed as recorded still writes it |
| `stands_for` | `NotYet` |  |
| `at` | `Place` | where it was introduced |

## `NativeLaws`

By which laws to rewrite what a native operation does not compute (`report::native_laws`).

| Form | Variant | What it says | Fields |
|---|---|---|---|
| `of-its-module` | `OfItsModule` | those that the operation's own module states | none |
| `of-the-numbers` | `OfTheNumbers` | one of the operations is the native numbers', and the set has clauses of none | none |
| `unary-clauses` | `UnaryClauses` | the set `unary_clauses` has clauses of one of the operations | none |

## `OfAModule`

Definitions of one module.

| Field | Type | What it is |
|---|---|---|
| `module` | `NamedItem` |  |
| `definitions` | `Vec<NamedItem>` |  |

## `Origin`

Where a metavariable came from (`meta::Origin`).

| Form | Variant | What it says | Fields |
|---|---|---|---|
| `blank` | `Blank` | a written `_` | none |
| `compiled` | `Compiled` | a part of what a function or a `mutual` block was compiled to, kept as a definition of its own; `of`: the function in hand when it was made | `of: NamedItem` |
| `component` | `Component` | one field of a record-typed metavariable that was split | `field: NamedItem`; `of: NotYet` |
| `field` | `Field` | an omitted implicit field of a constructor | `field: NamedItem`; `constructor: NamedItem` |
| `hole` | `Hole` | a hole | none |
| `implicit` | `Implicit` | an omitted implicit argument | `binder: NamedItem`; `head: NamedItem` |
| `in-words` | `InWords` | put into words when the metavariable was made | `said: NotYet` |
| `term-that-waits` | `TermThatWaits` | a term whose type antt has not confirmed; `written`: the term, abridged, if it stands in a text | `written: Option<Quoted>` |
| `where-bound` | `WhereBound` | a `where`-bound function | `function: NamedItem` |

## `Reason`

The clauses of a reason, in the order in which they are said. None of them is empty. The first opens with a dash, and each further one is joined by a semicolon, so that they read as one passage (`Legend::then`).

It holds `Vec<Clause>`, and the report writes it as that.

## `Remedy`
