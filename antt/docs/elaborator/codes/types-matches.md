# The types of fields that `crates/antt-elab/src/matter/matches.rs` declares

*Made by `tools/codes-page/codes.py --write` from the declarations in the sources. `devloop.sh` fails if they differ, so do not edit it by hand.*

How to read them: `README.md`.

## `Across`

Where a call in a `mutual` block gets smaller: what it passes at an argument of the function that it calls is a proper part of the pattern at an argument of the function in whose clause it stands (the matches specification, 11.9.1).

| Field | Type | What it is |
|---|---|---|
| `from` | `u32` | the argument of the function in whose clause the call stands, from 1, the implicit ones counted |
| `from_barred` | `Option<Bar>` | why that function cannot recurse on it, if it cannot |
| `to` | `u32` | the argument of the function that is called, counted likewise |
| `to_barred` | `Option<Bar>` | why that function cannot recurse on it, if it cannot |

## `Arose`

Where an equation arose.

| Form | Variant | What it says | Fields |
|---|---|---|---|
| `case` | `Case` | in the case of a constructor: between an index of the constructor's declared type and that of the type that is matched on (the matches specification, 5.2, 12.2, 13.4) | none |
| `opening` | `Opening` | out of an equation at a record type, which was taken apart: with the way down to the component, by the fields' names (the matches specification, 8.2) | `path: Vec<NamedItem>` |
| `rec-node` | `RecNode` | where the recursion goes more than one constructor deep: between an index of the type that is recursed on and its copy (the matches specification, 11.7) | none |

## `Asked`

Which rule was asking, and which of its premises (the matches specification, 18.3, rule C, 5).

| Field | Type | What it is |
|---|---|---|
| `rule` | `Rule` | the rule |
| `premise` | `Premise` | the premise |

## `Bar`

Why a function of a `mutual` block cannot recurse on one of its arguments, whatever the block's calls do (the matches specification, 11.9.2).

| Form | Variant | What it says | Fields |
|---|---|---|---|
| `no-below` | `NoBelow` | a recursion on it would have to be the function's first match, and is not `closed_by`: why it would have to be. `in_every_clause`: every clause writes a constructor there, and at an earlier argument too, which is matched first; else: some clause writes none there. | `closed_by: ClosedBy`; `in_every_clause: bool` |
| `no-constructor` | `NoConstructor` | no clause of the function writes a constructor there | none |
| `no-data-type` | `NoDataType` | its type is no data type | none |

## `Barred`

An argument at which some clause of a function of a `mutual` block writes a constructor, and on which it cannot recurse.

| Field | Type | What it is |
|---|---|---|
| `argument` | `u32` | which argument, from 1, the implicit ones counted |
| `bar` | `Bar` | why not |

## `Call`

A call of the function in a clause's body.

| Field | Type | What it is |
|---|---|---|
| `callee` | `Option<NamedItem>` | the function that is called: the caller itself, or another member of its block; none in an `elim` expression, where the "call" is a hypothesis's name (the matches specification, 12.4) Spelled only, as `Skeleton::head` is. |
| `at` | `Span` | where the call is written |
| `written` | `Quoted` | the call as it is written |

## `Clause`

A clause, or a case of an `elim` expression.

| Field | Type | What it is |
|---|---|---|
| `at` | `Span` | the whole clause, or the whole case |
| `number` | `u32` | from 1, as a reader counts |

## `Client`

For whom a witness was wanted (the matches specification, 17.3).

| Form | Variant | What it says | Fields |
|---|---|---|---|
| `left-out` | `LeftOut` | the type of what a step leaves out | none |
| `parameters` | `Parameters` | the parameters of the type of the argument that is recursed on | none |
| `solution` | `Solution` | the solution of Field or Binder | none |
| `stays` | `Stays` | the type of an argument at a pretype | none |

## `ClosedBy`

Why a declaration's shape has no such derived definition (the matches specification, 18.6).

| Form | Variant | What it says | Fields |
|---|---|---|---|
| `host` | `Host` | the host that declared the type asked for no derived definitions | none |
| `index` | `Index` | the type has an index | none |
| `mutual` | `Mutual` | the type stands in a `mutual` block | none |
| `path-constructor` | `PathConstructor` | the type has a path constructor | none |

## `Column`

What a call does at a place of the patterns (the matches specification, 11.2).

| Field | Type | What it is |
|---|---|---|
| `place` | `PatPlace` | the place |
| `does` | `Descent` | what the call does there |
| `barred_by` | `Option<Box<Call>>` | Where the call gets smaller there: another call that neither does so nor passes its pattern again, so that no recursion there serves both. Sought in the second run of a refused declaration. |

## `ComparedAt`

What a refused comparison compared: the owned twin of a conversion's no (the matches specification, 18.2).

| Field | Type | What it is |
|---|---|---|
| `sides` | `Sides` | the two values |
| `ty` | `Option<ShownTerm>` | the type at which they were compared; none where two types were |
| `reason` | `Reason` | The clauses after the sentence, at a comparison of the text's: what each `?N` that the two sides show stands for, which variables the text cannot name, which definitions stand by their signatures alone. Empty at any other comparison. |

## `CubeOrigin`

What a cube came from (the matches specification, 14.1).

| Form | Variant | What it says | Fields |
|---|---|---|---|
| `argument` | `Argument` | a dimension argument of the declared type | none |
| `constructor` | `Constructor` | a path constructor's case | `constructor: Box<NamedItem>` |
| `goal` | `Goal` | a goal that is an extension type, for whose dimensions the clauses write patterns | none |

## `Cut`

How a `mutual` block can be cut in two, going by the calls that its clauses write.

| Field | Type | What it is |
|---|---|---|
| `first` | `Vec<NamedItem>` | the functions that can be declared first: none of them calls one of `then`. In both lists functions that call each other stand together, after the others that they call. |
| `then` | `Vec<NamedItem>` | the other functions |

## `Derived`

A derived definition of a data type (the matches specification, 9.6).

| Form | Variant | What it says | Fields |
|---|---|---|---|
| `ap` | `Ap` | `Y.ap_c` | `constructor: Box<NamedItem>` |
| `below` | `Below` | `Y.Below` | none |
| `no-confusion` | `NoConfusion` | `Y.no_confusion` | none |
| `rec-below` | `RecBelow` | `Y.rec_below` | none |

## `Descent`

What a call does at a place.

| Form | Variant | What it says | Fields |
|---|---|---|---|
| `descends` | `Descends` | its argument is a proper part of the pattern | none |
| `neither` | `Neither` | neither | none |
| `repeats` | `Repeats` | its argument is the pattern again | none |

## `Entry`

An entry of the state.

| Field | Type | What it is |
|---|---|---|
| `name` | `Option<NamedItem>` | as the message's terms show it; none where nothing can name it |
| `ty` | `Option<ShownTerm>` | none at a cube, and where the crate told no more of the entry than its variable |
| `kind` | `EntryKind` | what kind of entry it is |
| `stands` | `Option<Stands>` | where it stands in the text's patterns; none for what stands at no pattern place (a hypothesis, an equation), and in a refusal that is made with no function's clauses in hand |

## `EntryKind`

What kind of entry it is.

| Form | Variant | What it says | Fields |
|---|---|---|---|
| `cube` | `Cube` | a cube: dimensions with their faces | none |
| `equation` | `Equation` | an equation | none |
| `hypothesis` | `Hypothesis` | an induction hypothesis, or the record of the hypotheses at every smaller part | none |
| `variable` | `Variable` | a variable | none |

## `Equation`

An equation `Id T v u` of a case: by the side, and never as left and right (the matches specification, 3.6).

| Field | Type | What it is |
|---|---|---|
| `ty` | `ShownTerm` | T |
| `target` | `ShownTerm` | v, the side of the constructor's declared target |
| `scrutinee` | `ShownTerm` | u, the side of the type that is matched on |
| `index` | `u32` | the index position that it descends from, from 1 |
| `path` | `Option<Vec<TargetStep>>` | where v stands in the constructor's declared type, beneath that index: the way down; an equation that a recursion puts has none |

## `FaceKind`

The kind of a face that is no earlier constructor's value (the matches specification, 14.1).

| Form | Variant | What it says | Fields |
|---|---|---|---|
| `coercion` | `Coercion` | a coercion | none |
| `composite` | `Composite` | a composition | none |
| `goal` | `Goal` | the goal's own boundary | none |
| `hypothesis` | `Hypothesis` | a recursive field, bare or applied | none |

## `Form`

The three forms of text that are a match (the matches specification, sections 4, 12, 13).

| Form | Variant | What it says | Fields |
|---|---|---|---|
| `clauses` | `Clauses` | a function's clauses | none |
| `local-elim` | `LocalElim` | an `elim` expression | none |
| `statement` | `Statement` | the statement of a clause | none |

## `FreePart`

A part of a side of an equation that may compute further.

| Field | Type | What it is |
|---|---|---|
| `term` | `ShownTerm` | the part |
| `by` | `MayComputeBy` | why it may compute further, as far as its head says |

## `HangsOn`

The last entry after `before` that a value or a type depends on, so that it does not live before `before` (`NotBefore`).

| Field | Type | What it is |
|---|---|---|
| `entry` | `Entry` | the entry |
| `typed_over_before` | `bool` | The entry's own type, read back, names `before`: as the two are declared, the entry cannot be bound before it. |

## `HeadKind`

The head form of a type.

| Form | Variant | What it says | Fields |
|---|---|---|---|
| `data` | `Data` | a data type | none |
| `declared-record` | `DeclaredRecord` | a declared record | none |
| `ext` | `Ext` | a path or extension type | none |
| `former` | `Former` | another former | none |
| `pi` | `Pi` | a function type | none |
| `record` | `Record` | a record type with no name: a `×` type | none |
| `stuck` | `Stuck` | none: it is stuck | none |
| `subtype` | `Subtype` | a cubical subtype | none |
| `universe` | `Universe` | a universe | none |

## `Hypothesis`

A hypothesis of the recursion that a refusal's terms show, by the name that they show it by. A clause names none: its author writes the recursive call.

| Field | Type | What it is |
|---|---|---|
| `shown_as` | `NamedItem` | the name by which the refusal's terms show it |
| `what` | `HypothesisOf` | what it is a hypothesis of |

## `HypothesisOf`

What a `Hypothesis` is one of.

| Form | Variant | What it says | Fields |
|---|---|---|---|
| `field` | `Field` | of one field of the constructor that the recursion has split on: what the function gives there; `field`: the field as it now stands, where that is known | `field: Option<ShownTerm>` |
| `record` | `Record` | The record of the hypotheses at every smaller part, by which a recursion more than one constructor deep goes. | none |

## `Invariant`

The invariants of a state (the matches specification, 3.9).

| Form | Variant | What it says | Fields |
|---|---|---|---|
| `names-what-has-left` | `NamesWhatHasLeft` | no value names a variable that has left | none |
| `order` | `Order` | the state's order is the order in which the term binds | none |
| `slots` | `Slots` | every slot's value has its slot's type | none |
| `telescope` | `Telescope` | the context is a well-typed telescope, and the goal a type over it | none |

## `MayComputeBy`

Why a stuck value may compute further: what stands at its head.

| Form | Variant | What it says | Fields |
|---|---|---|---|
| `a-definition-with-holes` | `ADefinitionWithHoles` | a definition that stands by its signature alone, since it, or its `mutual` block, has holes: it computes once they are filled | `definition: NamedItem` |
| `a-sealed-definition` | `ASealedDefinition` | a definition that does not unfold here: it computes where that is unfolded; the finding's `reason` says what to do about it | `definition: NamedItem` |
| `an-outer-variable` | `AnOuterVariable` | a variable that is bound outside the match: it computes at other values of that variable | `variable: NamedItem` |
| `something-else` | `SomethingElse` | none of these is seen at its head | none |

## `Missing`

