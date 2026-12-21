# The findings of the kind `TypeMismatch`, codes from `a` to `c`

*Made by `tools/codes-page/codes.py --write` from the declarations in the sources. `devloop.sh` fails if they differ, so do not edit it by hand.*

Declared in `crates/antt-elab/src/matter/type_mismatch.rs`. What the columns are: `README.md`.

| Code | Variant | What was found | Fields |
|---|---|---|---|
| `annotation-against-the-domain` | `AnnotationAgainstTheDomain` | The type written on a binder of a λ is another than the function's domain at that binder. `expected`: the domain. `actual`: the annotation. | `expected: ShownTerm`; `actual: ShownTerm`; `reason: Reason` |
| `bare-constructor-at-other-parameters` | `BareConstructorAtOtherParameters` | Inside a block, or under a `mod … where` line, a constructor of one of its data types is written by its bare name, and the expected type has other parameters than the block's. `whole`: how it is written at other parameters; none: antt knows no text for that. `unwritten`: a list literal stands for the name. `guest`: antt read the text for a front end, which has the paths that this lends. | `constructor: Box<NamedItem>`; `expected: ShownTerm`; `whole: Option<Quoted>`; `unwritten: bool`; `guest: bool`; `reason: Reason` |
| `binder-annotated-as-a-proof` | `BinderAnnotatedAsAProof` | A binder of a λ is annotated with the proofs of a cofibration. | none |
