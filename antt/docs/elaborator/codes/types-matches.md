





























































































































































# The types of fields that `crates/antt-elab/src/matter/matches.rs` declares
## `Across`
## `Arose`
## `Asked`
## `Bar`
## `Barred`
## `Call`
## `Clause`
## `Client`
## `ClosedBy`
## `Column`
## `ComparedAt`
## `CubeOrigin`
## `Cut`
## `Derived`
## `Descent`
## `Entry`
## `EntryKind`
## `Equation`
## `FaceKind`
## `Form`
## `FreePart`
## `HangsOn`
## `HeadKind`
## `Hypothesis`
## `HypothesisOf`
## `Invariant`
## `MayComputeBy`
## `Missing`
## `Near`
## `NotBefore`
## `Of`
## `Passed`
## `PassedWhy`
## `PatPlace`
## `PatStep`
## `Premise`
## `Pulls`
## `ReachStart`
## `Rule`
## `Side`
## `Sides`
## `Skeleton`
## `SkeletonHolds`
## `SkeletonPlace`
## `SolvedWhole`
## `Stands`
## `TargetPlace`
## `TargetStep`
## `TypeOrValue`
## `Valued`
## `ValueKind`
## `WrittenAs`
*Made by `tools/codes-page/codes.py --write` from the declarations in the sources. `devloop.sh` fails if they differ, so do not edit it by hand.*
A call in a `mutual` block, with where it gets smaller.
A call of the function in a clause's body.
A case that no clause covers (the matches specification, 4.8), as the clause that is to be written for it.
A clause, or a case of an `elim` expression.
A derived definition of a data type (the matches specification, 9.6).
A hypothesis of the recursion that a refusal's terms show, by the name that they show it by. A clause names none: its author writes the recursive call.
A label as a clause's left-hand side (the matches specification, 3.5, 4.8). It is FLAT: a pattern nests as deep as its author likes, and no type here nests with it, so that every walk over one is a loop.
A part of a side of an equation that may compute further.
A place in a constructor's declared target (the matches specification, 3.6).
A place in the patterns (the matches specification, 11.1): an argument of the function, and a path down through its pattern.
A premise of a rule, by what it asks.
A rule of the specification, by the step's name.
A side of an `Equation`.
A step of a `PatPlace`.
A step of a `TargetPlace`.
A value with its type.
A variable at a record type that an equation has solved whole.
A variable on which the function might have recursed, and was passed over (the matches specification, 11.3).
An argument at which some clause of a function of a `mutual` block writes a constructor, and on which it cannot recurse.
An argument's place in a `Skeleton`.
An entry of the state.
An equation `Id T v u` of a case: by the side, and never as left and right (the matches specification, 3.6).
For whom a witness was wanted (the matches specification, 17.3).
How a `mutual` block can be cut in two, going by the calls that its clauses write.
How a pattern writes a field of a constructor.
How to read them: `README.md`.
Of which match a refusal is: every finding's first field, boxed. Whether a refusal is a match's is asked of `super::Matter::of_a_match`, and never of a code's first letters.
The head form of a type.
The head form of a value.
The invariants of a state (the matches specification, 3.9).
The kind of a face that is no earlier constructor's value (the matches specification, 14.1).
The last entry after `before` that a value or a type depends on, so that it does not live before `before` (`NotBefore`).
The three forms of text that are a match (the matches specification, sections 4, 12, 13).
The two sides of a `ComparedAt`.
What a `Hypothesis` is one of.
What a call does at a place of the patterns (the matches specification, 11.2).
What a call does at a place.
What a cube came from (the matches specification, 14.1).
What a refused comparison compared: the owned twin of a conversion's no (the matches specification, 18.2).
What is near an equation that no step solves.
What is told where a type or a value was to depend on nothing from a certain variable on (to "live before" it), and does depend on something there (the matches specification, section 6).
What kind of entry it is.
What stands at a place of a `Skeleton`.
Where a call in a `mutual` block gets smaller: what it passes at an argument of the function that it calls is a proper part of the pattern at an argument of the function in whose clause it stands (the matches specification, 11.9.1).
Where an entry of the state stands in the patterns of the function's clauses (the matches specification, 11.1).
Where an equation arose.
Whether the type or the value was asked about.
Which rule was asking, and which of its premises (the matches specification, 18.3, rule C, 5).
Why a declaration's shape has no such derived definition (the matches specification, 18.6).
Why a function of a `mutual` block cannot recurse on one of its arguments, whatever the block's calls do (the matches specification, 11.9.2).
Why a recursion generalizes from the argument from which it does (the matches specification, 11.5).
Why a stuck value may compute further: what stands at its head.
Why it was passed over.
| `a-definition-with-holes` | `ADefinitionWithHoles` | a definition that stands by its signature alone, since it, or its `mutual` block, has holes: it computes once they are filled | `definition: NamedItem` |
| `a-sealed-definition` | `ASealedDefinition` | a definition that does not unfold here: it computes where that is unfolded; the finding's `reason` says what to do about it | `definition: NamedItem` |
| `absurd-split` | `AbsurdSplit` | an absurd split (the matches specification, 4.8) | none |
| `absurd-subtree` | `AbsurdSubtree` | an absurd subtree (the matches specification, 14.6) | none |
| `an-outer-variable` | `AnOuterVariable` | a variable that is bound outside the match: it computes at other values of that variable | `variable: NamedItem` |
| `ap` | `Ap` | `Y.ap_c` | `constructor: Box<NamedItem>` |
| `argument` | `Argument` | a dimension argument of the declared type | none |
| `argument` | `u32` | which argument of the function, from 1, the implicit ones counted |
| `argument` | `u32` | which argument, from 1, the implicit ones counted |
| `argument` | `u32` | which argument, from 1, the implicit ones counted |
| `arguments` | `u32` | how many arguments there are, the implicit ones counted (a missing case of an `elim` can leave out the implicit binders that the form opens) |
| `asked_of` | `TypeOrValue` | whether the type or the value was asked about |
| `asked` | `Asked` | the rule that asked |
| `at` | `HeadKind` | the head form of its type: a `×` type, or a declared record |
| `at` | `Span` | the whole clause, or the whole case |
| `at` | `Span` | where the call is written |
| `bar` | `Bar` | why not |
| `barred_by` | `Option<Box<Call>>` | Where the call gets smaller there: another call that neither does so nor passes its pattern again, so that no recursion there serves both. Sought in the second run of a refused declaration. |
| `before` | `Entry` | the variable that it was to live before |
| `below` | `Below` | `Y.Below` | none |
| `binder` | `Binder` | Binder (the matches specification, 7.6) | none |
| `block` | `Block` | in a block of functions the recursion generalizes all that stands before the argument that is recursed on (the matches specification, 11.9) | none |
| `body` | `Body` | a clause's body is read (the matches specification, 9.7) | none |
| `by` | `MayComputeBy` | why it may compute further, as far as its head says |
| `call` | `Call` | a call that counts writes something other than the argument's own variable at this place `call`: the call. `place`: the place. `one_element`: The argument's type has one element, so what the call writes there converts with the variable. Sought in the second run of a refused declaration (the matches specification, 18.2): `false` means either that it has not one element or that this has not yet been sought. | `call: Call`; `place: PatPlace`; `one_element: bool` |
| `call` | `Call` | how a call is served (the matches specification, 11.8) | none |
| `call` | `Call` | the call |
| `callee` | `Option<NamedItem>` | the function that is called: the caller itself, or another member of its block; none in an `elim` expression, where the "call" is a hypothesis's name (the matches specification, 12.4) Spelled only, as `Skeleton::head` is. |
| `caller` | `NamedItem` | the function in whose clause it stands |
| `candidate` | `Entry` | the variable |
| `carrying` | `Carrying` | a state is carried through a substitution (the matches specification, 7.9) | none |
| `case` | `Case` | in the case of a constructor: between an index of the constructor's declared type and that of the type that is matched on (the matches specification, 5.2, 12.2, 13.4) | none |
| `case` | `Skeleton` | the clause's left-hand side; of an `elim` expression, the case's pattern |
| `clauses` | `Clauses` | a function's clauses | none |
| `coercion` | `Coercion` | a coercion | none |
| `column` | `Column` | the choice of a column (the matches specification, 4.5) | none |
| `compared` | `ComparedAt` | the value and its copy at fresh variables |
| `component` | `Component` | a component of one | none |
| `composite` | `Composite` | a composition | none |
| `con` | `Con` | a field of a constructor pattern `constructor`: the constructor. `field`: among all that the constructor declares, its implicit fields counted, and then its dimensions; from 1. `written`: how a pattern writes that field. | `constructor: NamedItem`; `field: u32`; `written: WrittenAs` |
| `con` | `Con` | a field of a constructor, from 1 | `constructor: NamedItem`; `field: u32` |
| `con` | `Con` | a point constructor | none |
| `con` | `Con` | A split put `c Δc` there (the matches specification, 5.1): so many of the places that follow are its fields. In a missing case it may be a definition marked `pattern`, and those places its arguments. `constructor` is spelled as a PATTERN at that place of the text writes it: `(x)`, `D.c`. `operator`: its name is an operator's that is sure to be read in operator form there. | `constructor: NamedItem`; `parts: u32`; `operator: bool` |
| `constructor` | `Constructor` | a path constructor's case | `constructor: Box<NamedItem>` |
| `conversion` | `Conversion` | a conversion (the matches specification, 2.4) | none |
| `cube` | `Cube` | a cube: dimensions with their faces | none |
| `cycle-at-no-live-variable` | `CycleAtNoLiveVariable` | a cycle at no live variable (the matches specification, 7.4) | none |
| `data` | `Data` | a data type | none |
| `decided` | `Decided` | the equations decided it: a clause writes a blank there | `value: ShownTerm` |
| `declared-record` | `DeclaredRecord` | a declared record | none |
| `declared` | `Declared` | a declaration is read (the matches specification, 19.5) | none |
| `demanded` | `Demanded` | the text at the span gives one, and its surroundings demand the other | `expected: ShownTerm`; `actual: ShownTerm` |
| `descends` | `Descends` | its argument is a proper part of the pattern | none |
| `descends` | `Vec<Across>` | every pair of arguments between which it gets smaller |
| `dimension` | `Dimension` | a dimension | `name: Option<NamedItem>` |
| `does` | `Descent` | what the call does there |
| `either-way` | `EitherWay` | neither is the expected one | `one: ShownTerm`; `other: ShownTerm` |
| `emission` | `Emission` | a term is built (the matches specification, 19.6) | none |
| `empty` | `Option<NamedItem>` | An argument of that case, as `case` names it, whose type has no constructor that fits there: `elim y [ ]` will do for the clause's body. None: an absurd split was tried of each variable that `case` can name, and none is admitted. |
| `entry-sort` | `EntrySort` | the sort of an entry's type (the matches specification, 15.1) | none |
| `entry` | `Entry` | the entry |
| `equation` | `Equation` | an equation | none |
| `ext` | `Ext` | a path or extension type | none |
| `face` | `Face` | the face check (the matches specification, 14.5) | none |
| `field` | `Field` | a field of a record's pattern, whose label is not its place | `field: NamedItem` |
| `field` | `Field` | a record's field, by its name | `name: NamedItem` |
| `field` | `Field` | Field (the matches specification, 7.5) | none |
| `field` | `Field` | of one field of the constructor that the recursion has split on: what the function gives there; `field`: the field as it now stands, where that is known | `field: Option<ShownTerm>` |
| `first` | `Vec<NamedItem>` | the functions that can be declared first: none of them calls one of `then`. In both lists functions that call each other stand together, after the others that they call. |
| `former` | `Former` | another former | none |
| `from_barred` | `Option<Bar>` | why that function cannot recurse on it, if it cannot |
| `from` | `u32` | the argument of the function in whose clause the call stands, from 1, the implicit ones counted |
| `goal-head` | `GoalHead` | the head form of the type that an `elim [ … ]` is checked against (the matches specification, 12.2) | none |
| `goal-sort` | `GoalSort` | the goal is a Kan type (the matches specification, 15.4) | none |
| `goal` | `Goal` | a goal that is an extension type, for whose dimensions the clauses write patterns | none |
| `goal` | `Goal` | the goal's own boundary | none |
| `guard` | `Guard` | the rule's guard (the matches specification, 7.0) | none |
| `hangs_on` | `Option<HangsOn>` | On what it hangs. Sought in the second run of a refused declaration (the matches specification, 18.2): none until then, and none where nothing was found. |
| `head` | `Option<NamedItem>` | The function, as a clause that stands where its clauses stand writes it before its arguments: `f`, `◌+◌`, and `(x)` where the bare word would be read as a part of an operator's name. None at an `elim` expression. SPELLED ONLY: it has no whole name here, since a `where` function is no item of its module, and whether the function is one is not known where a refusal is made. |
| `heads-at-an-indexed-family` | `HeadsAtAnIndexedFamily` | one head constructor on both sides, of an indexed family, which is not invertible (the matches specification, 7.3) | none |
| `heads-at-path-constructors` | `HeadsAtPathConstructors` | a head constructor on each side, at a type with path constructors (the matches specification, 14.7) | none |
| `heads` | `Heads` | Heads (the matches specification, 7.7) | none |
| `holds` | `SkeletonHolds` | what stands there |
| `host` | `Host` | the host that declared the type asked for no derived definitions | none |
| `hypothesis` | `Hypothesis` | a recursive field, bare or applied | none |
| `hypothesis` | `Hypothesis` | an induction hypothesis, or the record of the hypotheses at every smaller part | none |
| `implicit` | `Option<NamedItem>` | at an implicit argument or field, its binder's name: it is written `{x = …}` |
| `ind` | `Ind` | `ind y` (the matches specification, 11.6) | none |
| `index` | `Index` | an index is read down (the matches specification, 11.5) | none |
| `index` | `Index` | an index of the type of the argument that is recursed on names it | `place: TargetPlace` |
| `index` | `Index` | the type has an index | none |
| `index` | `u32` | the index position that it descends from, from 1 |
| `index` | `u32` | the index position, from 1 |
| `indirect-slot` | `IndirectSlot` | a pattern at an indirect slot (the matches specification, 4.7) | none |
| `inside-a-cube` | `InsideACube` | a split after a cube (the matches specification, 14.4) | none |
| `invariant` | `Invariant` | an invariant of the state (the matches specification, 3.9) | none |
| `kind` | `EntryKind` | what kind of entry it is |
| `label` | `Skeleton` | `f p̄` as it stood where the premise failed |
| `leaf` | `Leaf` | a leaf (the matches specification, 9.7) | none |
| `left-out` | `LeftOut` | the type of what a step leaves out | none |
| `left-out` | `LeftOut` | the type of what the step leaves out lives before the solved variable (the matches specification, 6.3) | none |
| `local-elim` | `LocalElim` | an `elim` expression | none |
| `local-elim` | `LocalElim` | the `elim` expression (the matches specification, section 12) | none |
| `lowering` | `Lowering` | the lowering (the matches specification, section 9) | none |
| `mutual` | `Mutual` | functions declared together (the matches specification, 11.9) | none |
| `mutual` | `Mutual` | the type stands in a `mutual` block | none |
| `name` | `Option<NamedItem>` | as the message's terms show it; none where nothing can name it |
| `named_in_the_text` | `bool` | Whether the entry's name is one that a clause of the text writes at that place. Otherwise it is the signature's or a declaration's name for it, or is made up. |
| `named` | `Named` | in braces, by its name: it is an implicit field | `name: NamedItem` |
| `names-what-has-left` | `NamesWhatHasLeft` | no value names a variable that has left | none |
| `neither` | `Neither` | neither | none |
| `no-below` | `NoBelow` | a recursion on it would have to be the function's first match, and is not `closed_by`: why it would have to be. `in_every_clause`: every clause writes a constructor there, and at an earlier argument too, which is matched first; else: some clause writes none there. | `closed_by: ClosedBy`; `in_every_clause: bool` |
| `no-below` | `NoBelow` | it is not the variable that is matched on at that point, and its type supports no recursion deeper than one constructor | `closed_by: ClosedBy` |
| `no-confusion` | `NoConfusion` | `Y.no_confusion` | none |
| `no-constructor` | `NoConstructor` | no clause of the function writes a constructor there | none |
| `no-data-type` | `NoDataType` | its type is no data type | none |
| `no-head-form` | `NoHeadForm` | its type is no data type, or is stuck | none |
| `nth` | `Nth` | without braces: which, from 1, among the explicit fields and then the dimensions | `nth: u32` |
| `number` | `u32` | from 1, as a reader counts |
| `of_a_sibling` | `bool` | it calls another function of the block than that one |
| `one-element` | `OneElement` | One element (the matches specification, 7.1) | none |
| `opening` | `Opening` | an opening at a tuple pattern (the matches specification, 8.1) | none |
| `opening` | `Opening` | out of an equation at a record type, which was taken apart: with the way down to the component, by the fields' names (the matches specification, 8.2) | `path: Vec<NamedItem>` |
| `operator` | `bool` | Whether the function's name is an operator's that is sure to be read in operator form there: `a + b`. |
| `order` | `Order` | the state's order is the order in which the term binds | none |
| `other-side` | `OtherSide` | the other side lives before the solved variable (the matches specification, 7.5, 7.6) | none |
| `other` | `Other` | anything else | none |
| `parameters` | `Parameters` | the parameters live before the reach (the matches specification, 11.5) | none |
| `parameters` | `Parameters` | the parameters of the type of the argument that is recursed on | none |
| `part_of` | `Option<NamedItem>` | Where the text has a variable and the match has taken its value apart (an opening in the equations, 8.2): that variable, as the text names it. |
| `parted` | `Option<Box<Cut>>` | if the function that is called never calls the caller: the cut that puts it first |
| `path-con` | `PathCon` | a path constructor | none |
| `path-constructor` | `PathConstructor` | the type has a path constructor | none |
| `path` | `Option<Vec<TargetStep>>` | where v stands in the constructor's declared type, beneath that index: the way down; an equation that a recursion puts has none |
| `path` | `Vec<PatStep>` | the way down from that argument, through its pattern; empty: the argument itself |
| `path` | `Vec<TargetStep>` | the way down from that index, through constructors and records |
| `pi` | `Pi` | a function type | none |
| `place` | `PatPlace` | the place |
| `places` | `Vec<SkeletonPlace>` | The places IN PREORDER: each argument, and after a place that has parts, its parts, each again followed by its own. |
| `premise` | `Premise` | the premise |
| `reach` | `Reach` | what a node generalizes (the matches specification, 11.5) | none |
| `reason` | `Reason` | The clauses after the sentence, at a comparison of the text's: what each `?N` that the two sides show stands for, which variables the text cannot name, which definitions stand by their signatures alone. Empty at any other comparison. |
| `rec-below` | `RecBelow` | `Y.rec_below` | none |
| `rec-node` | `RecNode` | where the recursion goes more than one constructor deep: between an index of the type that is recursed on and its copy (the matches specification, 11.7) | none |
| `rec` | `Rec` | `rec y` (the matches specification, 11.7) | none |
| `record` | `Record` | a record type with no name: a `×` type | none |
| `record` | `Record` | an opening put a record there that takes no tuple pattern: one of the places that follow for each label | `labels: Vec<NamedItem>` |
| `record` | `Record` | Record (the matches specification, 7.2) | none |
| `record` | `Record` | The record of the hypotheses at every smaller part, by which a recursion more than one constructor deep goes. | none |
| `refute` | `Refute` | Refute (the matches specification, 7.4) | none |
| `repeats` | `Repeats` | its argument is the pattern again | none |
| `root` | `Root` | the initial state (the matches specification, 3.8) | none |
| `rule` | `Rule` | the rule |
| `scrutinee` | `Scrutinee` | the side of the type that is matched on | none |
| `scrutinee` | `ShownTerm` | u, the side of the type that is matched on |
| `search` | `Search` | the search for recursion nodes (the matches specification, 11.3) | none |
| `shown_as` | `NamedItem` | the name by which the refusal's terms show it |
| `sides-are-one` | `SidesAreOne` | the two sides are one variable, or one component of one: deletion, which is not taken (the matches specification, 7.10) | none |
| `sides-convert` | `SidesConvert` | the sides convert (the matches specification, 7.10) | none |
| `sides` | `Sides` | the two values |
| `slots` | `Slots` | every slot's value has its slot's type | none |
| `solution` | `Solution` | the solution of Field or Binder | none |
| `something-else` | `SomethingElse` | none of these is seen at its head | none |
| `split` | `Option<u32>` | For a case missing from a clause or case whose whole body is `elim y [ ]`: the index in `case.places` of the pattern for `y`. None if no place is `y`'s. |
| `split` | `Split` | a split (the matches specification, 5.1) | none |
| `stands` | `Option<Stands>` | where it stands in the text's patterns; none for what stands at no pattern place (a hypothesis, an equation), and in a refusal that is made with no function's clauses in hand |
| `statement` | `Statement` | the statement of a clause (the matches specification, section 13) | none |
| `statement` | `Statement` | the statement of a clause | none |
| `stays` | `Stays` | the type of an argument at a pretype | none |
| `stays` | `Stays` | the type of what stays lives before the variable in hand (the matches specification, 15.2) | none |
| `stuck` | `Stuck` | none: it is stuck | none |
| `subtype` | `Subtype` | a cubical subtype | none |
| `target` | `ShownTerm` | v, the side of the constructor's declared target |
| `target` | `Target` | the side of the constructor's declared type | none |
| `telescope` | `Telescope` | the context is a well-typed telescope, and the goal a type over it | none |
| `term` | `ShownTerm` | the part |
| `then` | `Vec<NamedItem>` | the other functions |
| `to_barred` | `Option<Bar>` | why that function cannot recurse on it, if it cannot |
| `to` | `u32` | the argument of the function that is called, counted likewise |
| `tuple` | `Tuple` | a component of a tuple pattern, from 1 | `component: u32` |
| `tuple` | `Tuple` | an opening put a tuple there (the matches specification, 8.1): so many of the places that follow are its components | `parts: u32` |
| `ty` | `Option<ShownTerm>` | none at a cube, and where the crate told no more of the entry than its variable |
| `ty` | `Option<ShownTerm>` | the type at which they were compared; none where two types were |
| `ty` | `ShownTerm` | its type |
| `ty` | `ShownTerm` | T |
| `type-head` | `TypeHead` | the head form of a type (the matches specification, 2.2) | none |
| `type` | `Type` | the equation's type lives before the solved variable (the matches specification, 7.5, 7.6) | none |
| `type` | `Type` | the type | none |
| `typed_over_before` | `bool` | The entry's own type, read back, names `before`: as the two are declared, the entry cannot be bound before it. |
| `universe` | `Universe` | a universe | none |
| `value-head` | `ValueHead` | the head form of a value (the matches specification, 2.3) | none |
| `value` | `ShownTerm` | the value |
| `value` | `Value` | the value | none |
| `variable` | `Entry` |  |
| `variable` | `Variable` | a live variable of the match | none |
| `variable` | `Variable` | a live variable; no name where no pattern names it | `name: Option<NamedItem>` |
| `variable` | `Variable` | a variable | none |
| `wall` | `Wall` | no cube with a face is crossed (the matches specification, 14.4) | none |
| `what` | `HypothesisOf` | what it is a hypothesis of |
| `whole` | `bool` | Whether it is that argument whole, which the signature declares. Otherwise it is a part of it: a field of a constructor pattern, a component of a tuple. |
| `why` | `PassedWhy` | why it was passed over |
| `witness` | `Witness` | the witness (the matches specification, 17.2) | none |
| `written_as` | `Form` | Which form of text the match is. Section 18.2 of the matches specification calls this field `form`, a name that the JSON keeps for itself (`super::may_name_a_field`). |
| `written` | `Quoted` | the call as it is written |
| Field | Type | What it is |
| Field | Type | What it is |
| Field | Type | What it is |
| Field | Type | What it is |
| Field | Type | What it is |
| Field | Type | What it is |
| Field | Type | What it is |
| Field | Type | What it is |
| Field | Type | What it is |
| Field | Type | What it is |
| Field | Type | What it is |
| Field | Type | What it is |
| Field | Type | What it is |
| Field | Type | What it is |
| Field | Type | What it is |
| Field | Type | What it is |
| Field | Type | What it is |
| Field | Type | What it is |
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
| Form | Variant | What it says | Fields |
| Form | Variant | What it says | Fields |
| Form | Variant | What it says | Fields |
| Form | Variant | What it says | Fields |
| Form | Variant | What it says | Fields |
| Form | Variant | What it says | Fields |
| Form | Variant | What it says | Fields |
| Form | Variant | What it says | Fields |
| Form | Variant | What it says | Fields |
| Form | Variant | What it says | Fields |
| Form | Variant | What it says | Fields |
| Form | Variant | What it says | Fields |
| Form | Variant | What it says | Fields |
| Form | Variant | What it says | Fields |
| Form | Variant | What it says | Fields |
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
|---|---|---|
|---|---|---|
|---|---|---|
|---|---|---|
|---|---|---|
|---|---|---|
|---|---|---|
|---|---|---|
|---|---|---|
|---|---|---|
|---|---|---|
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
|---|---|---|---|
|---|---|---|---|
|---|---|---|---|
|---|---|---|---|
|---|---|---|---|
|---|---|---|---|
|---|---|---|---|
|---|---|---|---|
|---|---|---|---|
|---|---|---|---|
|---|---|---|---|
|---|---|---|---|
|---|---|---|---|
|---|---|---|---|
|---|---|---|---|
|---|---|---|---|
|---|---|---|---|
|---|---|---|---|
|---|---|---|---|
|---|---|---|---|
|---|---|---|---|
