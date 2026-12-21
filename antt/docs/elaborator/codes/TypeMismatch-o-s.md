# The findings of the kind `TypeMismatch`, codes from `o` to `s`

*Made by `tools/codes-page/codes.py --write` from the declarations in the sources. `devloop.sh` fails if they differ, so do not edit it by hand.*

Declared in `crates/antt-elab/src/matter/type_mismatch.rs`. What the columns are: `README.md`.

| Code | Variant | What was found | Fields |
|---|---|---|---|
| `parameter-of-a-block-without-a-name` | `ParameterOfABlockWithoutAName` | A parameter that a block of declarations shares (in antt's text, of `mod _`) has no name. (No text is known to reach it: none writes such a parameter. A front end's tree can.) | none |
| `parameter-without-a-name` | `ParameterWithoutAName` | A parameter of a `data` or `record` declaration has no name. (No text is known to reach it: none writes such a parameter. A front end's tree can.) | none |
| `partial-element-off-its-face` | `PartialElementOffItsFace` | A partial element is used where the context does not entail the cofibration that it is defined on. | `defined_on: ShownTerm` |
| `path-type-given-too-few-arguments` | `PathTypeGivenTooFewArguments` | A constructor's type ends in a path-type definition that lacks an explicit argument. `nth`: the first of its arguments that is missing, from 1, the implicit ones counted and those of the enclosing `mod _` blocks not. | `path_type: NamedItem`; `nth: usize` |
| `path-type-given-too-many-arguments` | `PathTypeGivenTooManyArguments` | A constructor's type ends in a path-type definition applied to more than it takes. The error's place is the first argument too many. | `path_type: NamedItem` |
| `path-type-over-the-parameters-of-a-block` | `PathTypeOverTheParametersOfABlock` | A constructor's type ends in a path-type definition whose family or endpoints are parameters of the `mod _` block that it shares with the declaration. | `path_type: NamedItem` |
| `pattern-at-a-binder-sort` | `PatternAtABinderSort` | A tuple pattern or a record's pattern binds where the function's domain is a binder sort. | `domain_is: BinderSort` |
| `pattern-at-an-extension-type` | `PatternAtAnExtensionType` | A binder at an extension type is a pattern. | none |
| `pattern-binds-a-field-with-implicits` | `PatternBindsAFieldWithImplicits` | A record's pattern binds a name to a field that takes implicit arguments. | `field: NamedItem` |
