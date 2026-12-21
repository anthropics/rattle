# The findings of the kind `Scope`, codes from `t` to `z`

*Made by `tools/codes-page/codes.py --write` from the declarations in the sources. `devloop.sh` fails if they differ, so do not edit it by hand.*

Declared in `crates/antt-elab/src/matter/scope.rs`. What the columns are: `README.md`.

| Code | Variant | What was found | Fields |
|---|---|---|---|
| `tactic-that-the-front-end-refuses` | `TacticThatTheFrontEndRefuses` | A term that a front end hands over names a tactic that the front end refuses there. | `tactic: NamedItem` |
| `term-into-a-group-of-another-entry` | `TermIntoAGroupOfAnotherEntry` | A front end asked antt to read a term into a group that a builder of another entry made. | none |
| `two-constructors-of-one-type-lent` | `TwoConstructorsOfOneTypeLent` | A host lends two constructors of one data type under one name. | `data_type: NamedItem`; `under: NamedItem` |
| `two-dots-below-the-header` | `TwoDotsBelowTheHeader` | A `use` line among declarations has `..`. | none |
| `two-dots-for-other-parameters` | `TwoDotsForOtherParameters` | Two lines with `..` name modules that do not take the same parameters. The error's place is the second module's path. | `module: NamedModule`; `first: NamedModule` |
| `two-things-lent-under-one-name` | `TwoThingsLentUnderOneName` | A host lends two things under one name, and they are not both constructors. | `under: NamedItem` |
| `unfold-in-a-body-that-other-modules-can-unfold-opens-more-than-its-line` | `UnfoldInAShownBodyOpensMoreThanTheLine` | An `unfold … in` in such a body opens definitions that the `unfolding` line of `shown` does not name. antt turns each `unfold … in` into a constant, which other modules would meet stuck, and no text can write its name. It is not refused if each such constant is a field of the body whose type has one element at most. The error's place is the first such definition's name after `unfold`, or the name that led to it. `opened`: the definitions, each once, private or not; of a `mutual` block, those that count for one `pub` member. | `opened: Vec<ShownItem>`; `shown: Box<ShownDefinition>` |
| `unfoldable-on-an-abbreviated-block` | `UnfoldableOnAnAbbreviatedBlock` | A `mutual` block is marked `unfoldable` and `abbrev`, and has no `unfolding` line: it unfolds everywhere already. | none |
| `unfoldable-on-an-abbreviation-with-no-line` | `UnfoldableOnAnAbbreviationWithNoLine` | An `abbrev` with no `unfolding` line is marked `unfoldable`. (A group that a host builds is told the like by the session: `Finding::MarkedUnfoldableAndUnfoldsAlready`.) | `name: NamedItem` |
| `unfoldable-use-of-a-module` | `UnfoldableModule` | A `use` line marked `unfoldable` brings a module, which has no body. | `leaf: Box<Leaf>`; `module: NamedModule` |
| `unfoldable-use-of-a-module-that-shares-its-name` | `UnfoldableModuleBesideAnItem` | A line `unfoldable use a.b` ends at a module, and the table has a definition of the same spelling, whose body the line `write` would pass on. | `leaf: Box<Leaf>`; `module: NamedModule`; `write: Box<crate::message::Import>` |
| `unfoldable-use-of-no-definition` | `UnfoldableNoDefinition` | A `use` line marked `unfoldable` names something that is no definition: a type, a constructor, a record or a field has no body. | `leaf: Box<Leaf>` |
| `unfoldable-use-of-what-does-not-unfold-here` | `UnfoldableNotFromHere` | A `use` line marked `unfoldable` names a definition whose row gives the importer no right to unfold it. | `leaf: Box<Leaf>` |
