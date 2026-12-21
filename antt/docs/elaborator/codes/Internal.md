# The findings of the kind `Internal`

*Made by `tools/codes-page/codes.py --write` from the declarations in the sources. `devloop.sh` fails if they differ, so do not edit it by hand.*

Declared in `crates/antt-elab/src/matter/internal.rs`. What the columns are: `README.md`.

| Code | Variant | What was found | Fields |
|---|---|---|---|
| `checked-artifact-failed-to-load-part-way` | `CheckedArtifactFailedToLoadPartWay` | A module's checked artifact was refused when some of its rows were in already: the module is not checked in this run. `lies_below`: it lies in a directory below the cache, which the session only reads, and not in the cache's own. | `module: Box<NamedModule>`; `artifact: Box<FilePath>`; `lies_below: bool`; `why: Box<NotYet>`; `retired: Retired` |
| `derived-definition-rejected-by-the-kernel` | `DerivedDefinitionRejectedByTheKernel` | The kernel refuses a definition that antt derives for a `data` declaration, and not for a limit. The type and its constructors are admitted. | `definition: Box<NamedItem>`; `sentence: Box<NotYet>` |
| `elaboration-stopped-on-an-internal-check` | `ElaborationStoppedOnAnInternalCheck` | An internal check of antt's failed while a declaration was elaborated, and its task stopped there. The error's place is the declaration's or the block's first name, or the value of an `open` line. `what`: what the check said. `at`: the text that was being elaborated; none: no place was kept. | `what: Box<NotYet>`; `at: Option<Box<Stretch>>` |
| `header-read-before-parsing-is-not-that-of-the-parsed-text` | `HeaderReadBeforeParsingIsNotThatOfTheParsedText` | The header that antt read from a module's text before it parsed the text is not the parsed text's. | `module: Box<NamedModule>` |
| `imported-module-stopped-on-a-fault-of-antt` | `ImportedModuleStoppedOnAFaultOfAntt` | A file stopped at a `use` line or by a path because the module could not be had, and what had stopped that module is a fault of antt's. So nothing is wrong with the file. The words are the refusal, as it stood. `refusal`: the refusal. | `refusal: HeldMessage` |
| `match-internal-derived-definition-wanting` | `MatchInternalDerivedDefinitionWanting` | A fault of antt's: a derived definition that the shape of a data type's declaration promises is not there, and was not refused (the matches specification, 18.6). `data_type`: the data type. `wanted`: which derived definition. | `of: Box<Of>`; `data_type: Box<NamedItem>`; `wanted: Derived` |
