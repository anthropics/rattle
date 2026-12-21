









































































# The types of fields that `crates/antt-elab/src/elab/forms/simp.rs` declares
## `BinderOfALine`
## `BoundMet`
## `ByOmega`
## `ByTheClosure`
## `Ended`
## `Entry`
## `EntryIs`
## `FieldToList`
## `Fitting`
## `ForEver`
## `Gives`
## `LookedIn`
## `Met`
## `NoneApplied`
## `NotApplied`
## `OfIff`
## `OfItsParts`
## `Pass`
## `RefusedLine`
## `RewritingStopped`
## `Searched`
## `WalkStoppedAt`
## `Wanted`
## `WhyNot`
*Made by `tools/codes-page/codes.py --write` from the declarations in the sources. `devloop.sh` fails if they differ, so do not edit it by hand.*
A field of a hypothesis that is a pair or a record, or of such a field. `simp` takes no hypothesis apart, but the list can name the field.
A line of types, or a function, that the kernel refused.
A rule that fits the goal of a `search`.
An entry of a tactic's list, or a member of a set that the list names. (Its place in the text is not kept. The tactics hold an entry's text and not its place once the list is read; and a refusal that is about one entry stands at that entry.)
An equation of the list fits a part of a goal, and was not applied there for want of a premise.
An equation of the list that may fit a part, and was not applied.
How a search that may take only so many steps ended, if it found no proof.
How many of a list's equations end in `A ↔ B`. Those are tried at fewer places than the others.
How the rounds of a rewriting go on for ever (spec §4.13, "What goes on for ever"). The first two are seen: a round begins with the goal that an earlier round began with. The other two are rules of thumb: the rounds are stopped without proof that they would never end.
How to read them: `README.md`.
One thing that `search` tried after its first search had found nothing (spec §4.13, "`search`"), with what it came to. Each is tried only where it can add something, so a refusal lists few.
The binder of a `RefusedLine`.
The bound for which `search` did not try every way.
The bound that cut short a search for the proof of a side condition, of `simp`'s or of `rw`'s.
What `omega` came to when `search` asked it.
What `search` had come to when it found no proof.
What a `simp` found where equations of its list may fit, and none was applied.
What a round of `simp` gives.
What an entry is whose side that is to be found is a bare variable (`Finding::SideToFindIsABareVariable`): what to do instead goes by it.
What came of searching for each part of a goal by itself, if that gave no proof.
What congruence closure came to when `search` asked it.
Where a `simp` that rewrote nothing has looked.
Where the walk that runs lemmas forward stopped.
Why an equation was not applied at a part that it may fit.
Why the rewriting of a goal of `search`'s was stopped, and the goal left as it stood.
| `a-constructor` | `AConstructor` | the bare name of a constructor, of a path | none |
| `a-definition-or-a-term` | `ADefinitionOrATerm` | the bare name of a definition, or any other term | none |
| `a-fact-left-out` | `AFactLeftOut` | a fact that a lemma yielded forward was left out, since one look at it took too many steps `lemma`: the first such lemma. | `lemma: Entry` |
| `a-function` | `AFunction` | a function from a proof of what is left to a proof of what stood, or back: a round of lemmas that end in `A ↔ B` | none |
| `a-line-of-types` | `ALineOfTypes` | a line of types from what stood to what is left | none |
| `a_dimension` | `bool` |  |
| `after-its-rounds` | `AfterItsRounds` | it had made as many rounds as one rewriting may make | `rounds: usize` |
| `an-empty-type` | `AnEmptyType` | a search for a proof of an empty type, from which any goal follows: made where something in reach is one or ends in one | `ended: Ended` |
| `argument-not-of-its-type` | `ArgumentNotOfItsType` | what stands at the part for one of its arguments could not be confirmed to have that argument's type | none |
| `argument-not-supplied` | `ArgumentNotSupplied` | the match does not settle one of its arguments (most often a side condition), and nothing supplies that argument `of_type`: the argument's type; `None` if that mentions a variable which is bound inside what is rewritten. `cut_short_by`: the bounds that cut a search for it short, each once. `at_a_numeral`: a numeral stood where the equation has a constructor, which `simp` does not read so. `a_field_has_it`: a field of a hypothesis that has the argument's type. | `of_type: Option<ShownTerm>`; `cut_short_by: Vec<BoundMet>`; `at_a_numeral: bool`; `a_field_has_it: Option<FieldToList>` |
| `argument-of-a-congruence-not-shown` | `ArgumentOfACongruenceNotShown` | of a congruence: the part does not show one of its arguments | none |
| `at_listed_terms` | `Vec<Entry>` | the lemmas that the searches took only at listed terms, since such a term fits an argument of a record type (`omega` and `grind` get them whole) |
| `beneath` | `Option<BinderOfALine>` | its binder; none where it is shown whole |
| `besides` | `Option<HeldMessage>` | A definition or an axiom that the list names has fitted nothing as a lemma, and cannot be opened where the call stands either: the refusal to open it. (Told here only where an argument was not supplied. Else it is the call's refusal.) |
| `broke-off` | `BrokeOff` | it broke off after so many steps | `after: u64` |
| `broke-off` | `BrokeOff` | the steps that the parts may take together were spent `after`: how many steps that is. `before`: the part that was not begun, by the fields that lead to it. | `after: u64`; `before: Vec<NamedItem>` |
| `brought_by` | `Option<Quoted>` | The set that brought the entry, as its name is written in the list, cut after 60 bytes. `None` of an entry that the list writes itself, whether or not a set of the list holds it too. (A refusal that is made while the list is being read goes by what was read so far: there an entry has the set that brought it, though the list writes it further on. So it has in what `simp` finds of its list, since `simp` goes by the first mention of a name.) |
| `building-records` | `BuildingRecords` | a search in which a record or a pair is proved by its fields | `ended: Ended` |
| `by-grind` | `ByGrind` | `grind`, which the call asked, ran on in one computation and was broken off | none |
| `closure` | `Closure` | congruence closure, asked at the call's own goal | `came_to: ByTheClosure` |
| `computes-back` | `ComputesBack` | one equation does it alone: what it rewrites a term to computes back to that term | `entry: Entry` |
| `congruence-does-not-take-the-result` | `CongruenceDoesNotTakeTheResult` | of a congruence: applied to what the part beneath it becomes, it is ill typed | none |
| `congruence` | `Congruence` | a search in which a path between two applications of one constructor is proved by its arguments' paths | `ended: Ended` |
| `converse-functions` | `ConverseFunctions` | a lemma whose type ends in a pair of converse functions, `(A → B) × (B → A)` | none |
| `count` | `Count` | `most` had fitted | `most: u32` |
| `count` | `Count` | at its count of facts | none |
| `count` | `Count` | the call's count was spent (`Searched::fits`) `a_way_takes`: Where a search kept unknowns: what each way of closing a premise that holds one takes of the count. A lemma that fits takes 1. | `a_way_takes: Option<u32>` |
| `depth` | `Depth` | a branch came to be `most` deep, with more still to try | `most: u32` |
| `depth` | `Depth` | a branch came to be as many lemmas deep as the call lets it (`Searched::depth`), with lemmas still to try | none |
| `depth` | `Depth` | at the call's depth | none |
| `depth` | `u32` | how many lemmas deep a branch may go, in each of the searches: the call's `depth n`, or the default |
| `does-not-join-the-sides` | `DoesNotJoinTheSides` | the goal's two sides are apart at the end `cut_short`: its small share of computing has left something out, so that `cc` would compute more, or the laws of constructors were broken off. | `cut_short: bool` |
| `end_alike` | `Vec<Entry>` | If none fits: the lemmas of the list that take arguments and end in the relation in which the goal ends, if they are at most three. (Not of a path.) |
| `entered_the_goal` | `bool` | the goal, or the part of it that was left, is written as a function type, whose binders the searches have entered |
| `entry` | `Entry` |  |
| `equation` | `Entry` |  |
| `every-equation` | `EveryEquation` | all do | none |
| `every-premise` | `EveryPremise` | a search in which each premise that shows an argument which the goal does not show is looked to in its turn | `ended: Ended` |
| `field` | `ShownTerm` |  |
| `fields_left_unproved` | `Vec<NamedItem>` | of a goal that is itself a record or a pair: the fields of which no search found a proof, each looked for by itself |
| `fits-its-own-result` | `FitsItsOwnResult` | what the equation rewrites a term to holds an instance of the side that it rewrites, whatever its arguments are, and it has been applied to its own result `rounds` rounds in a row | `entry: Entry`; `rounds: usize` |
| `fits_a_part_of` | `Option<ShownTerm>` | the goal that it fits a part of, if that is not the call's own: one that the search came to |
| `fits` | `u32` | how many lemmas may fit, in each of the searches: the call's `fits n`, or the default |
| `fitting` | `Vec<Fitting>` | The rules that fit the goal as it stands. A premise of each was left unproved; or, under a bound of 0, none was applied. |
| `forward` | `Forward` | a search with what the listed lemmas of one premise yield, run forward from the hypotheses, the listed terms and the fields `yielded`: how many facts they yielded. `ended`: `None`: they yielded nothing, and no search was made. `walk_stopped_at`: the walk that ran them forward stopped before it had run them all. | `yielded: usize`; `ended: Option<Ended>`; `walk_stopped_at: Option<WalkStoppedAt>` |
| `found-nothing` | `FoundNothing` | it found nothing | none |
| `given-up` | `GivenUp` | it was given up after so many steps, which is what `search` gives it | `after: u64` |
| `goal-is-not-read` | `GoalIsNotRead` | the goal is none that it reads | none |
| `goal` | `ShownTerm` |  |
| `grind` | `Grind` | `grind`, asked because the list holds `omega`'s set `refusal`: its refusal, whole, with its own matter. `checked`: the kernel has checked the values at which it says that the goal fails. | `refusal: HeldMessage`; `checked: bool` |
| `has_a_list` | `bool` | the call has a list |
| `hypothesis` | `Hypothesis` | a hypothesis that is a function | `shown: ShownTerm` |
| `ill-typed-as-settled` | `IllTypedAsSettled` | with the arguments that the list settled for it the instance is ill typed `by`: the listed terms that settled them, as they are written, each once; perhaps none. | `by: Vec<Quoted>` |
| `item` | `Option<NamedItem>` | The declaration that the entry names, with its whole name and its module, if the entry is the bare name of a definition or of a constructor. `None` of any other term: an application, a variable, a `where`-bound function. It is spelled by the last part of its name, and whether a text can write that where the call stands is not asked: so `is_out_of_reach()` is never set. Go by `whole()`. The item may be private to another module, so a text that writes its whole name need not be admitted. |
| `its-parts` | `ItsParts` | each part of the goal, a record or a pair, searched for by itself, as the call's own goal is | `came_to: OfItsParts` |
| `left` | `Left` | No proof was found of a part: the first such. Of its searches only this much is kept; `search` written at that part tells the rest. `path`: the fields that lead from a proof of the goal to the part, from the outside in. `part`: the part's type. `met`: the bound that the part's searches met, if they met one. `by_omega`: what `omega` came to at the part, if it was asked. `by_the_closure`: what congruence closure came to at the part, if it was asked. | `path: Vec<NamedItem>`; `part: ShownTerm`; `met: Option<Met>`; `by_omega: Option<ByOmega>`; `by_the_closure: Option<ByTheClosure>` |
| `lemma` | `Lemma` | a lemma of the list or of one of its sets `shown`: The lemma as a term where the call stands. `None` of a constructor, which is told as the list writes it and not as the function that it is taken for. | `entry: Entry`; `shown: Option<ShownTerm>` |
| `level-not-shown` | `LevelNotShown` | neither the part nor a listed record shows one of its level parameters | none |
| `lists_a_bare_name` | `bool` | some lemma of the list is a bare name, so that one could give it its arguments |
| `looked` | `LookedIn` |  |
| `name` | `NamedItem` | the name by which it is shown |
| `no-equation` | `NoEquation` | none does | none |
| `no-proof-is-well-typed` | `NoProofIsWellTyped` | the equations join the goal's sides, and the kernel takes no proof that is read off | none |
| `not_applied` | `Vec<NotApplied>` | In the order in which they were met; never empty. An entry can stand here more than once: with another reason, or where it gives several equations. |
| `nothing-to-go-by` | `NothingToGoBy` | The goal is no path between terms of one type, or something in it is open, or there is no equation. (No word says so.) | none |
| `of-a-later-search` | `OfALaterSearch` | neither `depth` nor `fits`: one of the later searches, the walk over the fields or a tactic that `search` asks broke off or was cut short (`Searched::passes` says which), or was left to a part's parts, or the call's `parts n` left a record whole | none |
| `of_iff` | `OfIff` |  |
| `omega` | `Omega` | `omega`, asked at the call's own goal, since the list holds its set | `came_to: ByOmega` |
| `passes` | `Vec<Pass>` | what was tried after the first search, in the order in which it was tried |
| `premise` | `ShownTerm` | the premise of which no proof was found |
| `puts-its-own-term-back` | `PutsItsOwnTermBack` | the equation has rewritten a term to one that contains that same term, and then that copy too, `rounds` rounds in a row | `entry: Entry`; `rounds: usize` |
| `ran-to-the-ceiling` | `RanToTheCeiling` | one computation in it ran on, so it was broken off | none |
| `refused` | `Refused` | It found no proof. Its refusal, whole: with its own matter, an `omega::Finding`. The sentence quotes what it found, and not its advice. | `refusal: HeldMessage` |
| `rewrites` | `Rewritten` |  |
| `rewriting` | `Rewriting` | a search in which a goal that nothing else proves is rewritten by the list's equations `equations`: the first few of the list's equations, each once. `more_equations`: how many more there are. `stopped`: rewritings that were stopped, each kind once. `wanted`: the first few premises for want of which an equation that fits was not applied. `more_wanted`: how many more there are. `rewritten_to`: what the call's own goal was rewritten to. | `ended: Ended`; `equations: Vec<Entry>`; `more_equations: usize`; `stopped: Vec<RewritingStopped>`; `wanted: Vec<Wanted>`; `more_wanted: usize`; `rewritten_to: Option<ShownTerm>` |
| `rewriting` | `Rewriting` | the goal rewritten by the list's equations | none |
| `shown` | `ShownTerm` | its body, beneath the binder; or the whole of it |
| `shows_a_call_that_was_read` | `bool` | the goal as it is shown shows a stuck eliminator as the call that the author wrote, where a tactic sees no call |
| `shut` | `Option<Shut>` | the goal, or the part of it that was left, if the call cannot build it from its fields |
| `some-equations` | `SomeEquations` | some do, and some do not | none |
| `sought_what_fits` | `bool` | those were sought, which the run for advice does |
| `steps` | `Steps` | at its count of steps | none |
| `the-constructors-congruence` | `TheConstructorsCongruence` | the congruence of the constructor at both ends of the goal, a path | none |
| `the-goals-constructor` | `TheGoalsConstructor` | the constructor of the goal's own type, a record or a pair | none |
| `under-binders` | `UnderBinders` | a search with the matcher's second reading, which goes under binders; it takes no field | `ended: Ended` |
| `undo-one-another` | `UndoOneAnother` | the equations undo one another `entries`: The entries whose equations were applied since the earlier round, in the order in which they were applied, each text once. There may be one only: an entry can give several equations. Of two entries whose texts are cut to the same 60 bytes only the first is here. | `entries: Vec<Entry>` |
| `whole` | `ShownTerm` | the goal, or the hypothesis's type |
| `why` | `WhyNot` |  |
| `with-fields-and-unknowns` | `WithFieldsAndUnknowns` | a search with the fields and with unknowns. (If it broke off, `Pass::WithFields` says so.) | none |
| `with-fields` | `WithFields` | a search with the fields of the hypotheses and of the listed terms that are records `tried`: how many fields there are. With none, no search was made. `broke_off_after`: It broke off after so many steps; or the search with fields and unknowns did. `a_function`: the first field that is a function and is not itself listed: such a one is no rule. | `tried: usize`; `broke_off_after: Option<u64>`; `a_function: Option<ShownTerm>`; `not_looked_into: NotLookedInto` |
| `with-unknowns` | `WithUnknowns` | a search in which a rule may keep an unknown: an argument that the goal does not show | none |
| `would-leave-it-as-written` | `WouldLeaveItAsWritten` | it would leave the part as it is written | none |
| `would-never-end` | `WouldNeverEnd` | it would never end, or is taken not to | `why: ForEver` |
| `would-not-make-it-smaller` | `WouldNotMakeItSmaller` | it permutes or repeats its variables, and would not make the term smaller | none |
| `written` | `Quoted` | how the list can write it |
| `written` | `Quoted` | The entry as messages write it: its text in the list, with its mark, cut after 60 bytes. Of a set's member, which is written nowhere in the call: as the call could write it. |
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
