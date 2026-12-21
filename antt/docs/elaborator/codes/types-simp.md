# The types of fields that `crates/antt-elab/src/elab/forms/simp.rs` declares

*Made by `tools/codes-page/codes.py --write` from the declarations in the sources. `devloop.sh` fails if they differ, so do not edit it by hand.*

How to read them: `README.md`.

## `BinderOfALine`

The binder of a `RefusedLine`.

| Field | Type | What it is |
|---|---|---|
| `name` | `NamedItem` | the name by which it is shown |
| `a_dimension` | `bool` |  |

## `BoundMet`

The bound that cut short a search for the proof of a side condition, of `simp`'s or of `rw`'s.

| Form | Variant | What it says | Fields |
|---|---|---|---|
| `count` | `Count` | `most` had fitted | `most: u32` |
| `depth` | `Depth` | a branch came to be `most` deep, with more still to try | `most: u32` |

## `ByOmega`

What `omega` came to when `search` asked it.

| Form | Variant | What it says | Fields |
|---|---|---|---|
| `given-up` | `GivenUp` | it was given up after so many steps, which is what `search` gives it | `after: u64` |
| `goal-is-not-read` | `GoalIsNotRead` | the goal is none that it reads | none |
| `ran-to-the-ceiling` | `RanToTheCeiling` | one computation in it ran on, so it was broken off | none |
| `refused` | `Refused` | It found no proof. Its refusal, whole: with its own matter, an `omega::Finding`. The sentence quotes what it found, and not its advice. | `refusal: HeldMessage` |

## `ByTheClosure`

What congruence closure came to when `search` asked it.

| Form | Variant | What it says | Fields |
|---|---|---|---|
| `does-not-join-the-sides` | `DoesNotJoinTheSides` | the goal's two sides are apart at the end `cut_short`: its small share of computing has left something out, so that `cc` would compute more, or the laws of constructors were broken off. | `cut_short: bool` |
| `no-proof-is-well-typed` | `NoProofIsWellTyped` | the equations join the goal's sides, and the kernel takes no proof that is read off | none |
| `nothing-to-go-by` | `NothingToGoBy` | The goal is no path between terms of one type, or something in it is open, or there is no equation. (No word says so.) | none |

## `Ended`

How a search that may take only so many steps ended, if it found no proof.

| Form | Variant | What it says | Fields |
|---|---|---|---|
| `broke-off` | `BrokeOff` | it broke off after so many steps | `after: u64` |
| `found-nothing` | `FoundNothing` | it found nothing | none |

## `Entry`

An entry of a tactic's list, or a member of a set that the list names. (Its place in the text is not kept. The tactics hold an entry's text and not its place once the list is read; and a refusal that is about one entry stands at that entry.)

| Field | Type | What it is |
|---|---|---|
| `written` | `Quoted` | The entry as messages write it: its text in the list, with its mark, cut after 60 bytes. Of a set's member, which is written nowhere in the call: as the call could write it. |
| `item` | `Option<NamedItem>` | The declaration that the entry names, with its whole name and its module, if the entry is the bare name of a definition or of a constructor. `None` of any other term: an application, a variable, a `where`-bound function. It is spelled by the last part of its name, and whether a text can write that where the call stands is not asked: so `is_out_of_reach()` is never set. Go by `whole()`. The item may be private to another module, so a text that writes its whole name need not be admitted. |
| `brought_by` | `Option<Quoted>` | The set that brought the entry, as its name is written in the list, cut after 60 bytes. `None` of an entry that the list writes itself, whether or not a set of the list holds it too. (A refusal that is made while the list is being read goes by what was read so far: there an entry has the set that brought it, though the list writes it further on. So it has in what `simp` finds of its list, since `simp` goes by the first mention of a name.) |

## `EntryIs`

What an entry is whose side that is to be found is a bare variable (`Finding::SideToFindIsABareVariable`): what to do instead goes by it.

| Form | Variant | What it says | Fields |
|---|---|---|---|
| `a-constructor` | `AConstructor` | the bare name of a constructor, of a path | none |
| `a-definition-or-a-term` | `ADefinitionOrATerm` | the bare name of a definition, or any other term | none |
| `converse-functions` | `ConverseFunctions` | a lemma whose type ends in a pair of converse functions, `(A → B) × (B → A)` | none |

## `FieldToList`

A field of a hypothesis that is a pair or a record, or of such a field. `simp` takes no hypothesis apart, but the list can name the field.

| Field | Type | What it is |
|---|---|---|
| `field` | `ShownTerm` |  |
| `written` | `Quoted` | how the list can write it |

## `Fitting`

A rule that fits the goal of a `search`.

| Form | Variant | What it says | Fields |
|---|---|---|---|
| `hypothesis` | `Hypothesis` | a hypothesis that is a function | `shown: ShownTerm` |
| `lemma` | `Lemma` | a lemma of the list or of one of its sets `shown`: The lemma as a term where the call stands. `None` of a constructor, which is told as the list writes it and not as the function that it is taken for. | `entry: Entry`; `shown: Option<ShownTerm>` |
| `rewriting` | `Rewriting` | the goal rewritten by the list's equations | none |
| `the-constructors-congruence` | `TheConstructorsCongruence` | the congruence of the constructor at both ends of the goal, a path | none |
| `the-goals-constructor` | `TheGoalsConstructor` | the constructor of the goal's own type, a record or a pair | none |

## `ForEver`

How the rounds of a rewriting go on for ever (spec §4.13, "What goes on for ever"). The first two are seen: a round begins with the goal that an earlier round began with. The other two are rules of thumb: the rounds are stopped without proof that they would never end.

| Form | Variant | What it says | Fields |
|---|---|---|---|
| `computes-back` | `ComputesBack` | one equation does it alone: what it rewrites a term to computes back to that term | `entry: Entry` |
| `fits-its-own-result` | `FitsItsOwnResult` | what the equation rewrites a term to holds an instance of the side that it rewrites, whatever its arguments are, and it has been applied to its own result `rounds` rounds in a row | `entry: Entry`; `rounds: usize` |
| `puts-its-own-term-back` | `PutsItsOwnTermBack` | the equation has rewritten a term to one that contains that same term, and then that copy too, `rounds` rounds in a row | `entry: Entry`; `rounds: usize` |
| `undo-one-another` | `UndoOneAnother` | the equations undo one another `entries`: The entries whose equations were applied since the earlier round, in the order in which they were applied, each text once. There may be one only: an entry can give several equations. Of two entries whose texts are cut to the same 60 bytes only the first is here. | `entries: Vec<Entry>` |

## `Gives`

What a round of `simp` gives.

| Form | Variant | What it says | Fields |
|---|---|---|---|
| `a-function` | `AFunction` | a function from a proof of what is left to a proof of what stood, or back: a round of lemmas that end in `A ↔ B` | none |
| `a-line-of-types` | `ALineOfTypes` | a line of types from what stood to what is left | none |

## `LookedIn`

Where a `simp` that rewrote nothing has looked.

| Field | Type | What it is |
|---|---|---|
| `rewrites` | `Rewritten` |  |
| `whole` | `ShownTerm` | the goal, or the hypothesis's type |
| `of_iff` | `OfIff` |  |

## `Met`

The bound for which `search` did not try every way.

| Form | Variant | What it says | Fields |
|---|---|---|---|
| `by-grind` | `ByGrind` | `grind`, which the call asked, ran on in one computation and was broken off | none |
| `count` | `Count` | the call's count was spent (`Searched::fits`) `a_way_takes`: Where a search kept unknowns: what each way of closing a premise that holds one takes of the count. A lemma that fits takes 1. | `a_way_takes: Option<u32>` |
| `depth` | `Depth` | a branch came to be as many lemmas deep as the call lets it (`Searched::depth`), with lemmas still to try | none |
| `of-a-later-search` | `OfALaterSearch` | neither `depth` nor `fits`: one of the later searches, the walk over the fields or a tactic that `search` asks broke off or was cut short (`Searched::passes` says which), or was left to a part's parts, or the call's `parts n` left a record whole | none |
