# The findings of the kind `NotASignature`

*Made by `tools/codes-page/codes.py --write` from the declarations in the sources. `devloop.sh` fails if they differ, so do not edit it by hand.*

Declared in `crates/antt-elab/src/matter/not_a_signature.rs`. What the columns are: `README.md`.

| Code | Variant | What was found | Fields |
|---|---|---|---|
| `binder-of-a-recursive-field-not-explicit` | `BinderOfARecursiveFieldNotExplicit` | A binder of a recursive field's type, `(ȳ : B̄) → X ē`, is not explicit. | `binder: Option<NamedItem>`; `written: NotExplicit` |
| `boundary-in-parentheses` | `BoundaryInParentheses` | After a constructor's dimensions stands a cubical subtype in brackets, `(i : 𝕀) → (X … [ … ])`, where the target and the boundary stand bare. `dimensions`: the dimensions before it, those that have names. | `dimensions: Vec<NamedItem>` |
| `coe-in-a-face` | `CoeInAFace` | A `coe` stands in a face at a position whose type has indices. | none |
| `coe-in-a-face-along-another-type` | `CoeAlongAnotherType` | The line of an `fcoe` in a face is headed by something other than a type being declared. `position`: the type of the position that the `fcoe` stands at. | `declared: Declared`; `position: NamedItem` |
| `coe-in-a-face-leaves-its-sort` | `CoeLeavesItsSort` | The line of an `fcoe` in a face lies in another type of the `mutual` block than the position that the `fcoe` stands at. | `position: NamedItem`; `line_in: NamedItem` |
| `coe-in-a-face-without-indices` | `CoeWithoutIndices` | A `coe`, an `fcoe` or a `tcoe` stands in a face at a position whose type has no indices. | `position: NamedItem` |
| `com-in-a-face` | `ComInAFace` | A `com` stands in a face. `position`: the type of the position that it stands at. `indices`: how many indices that type has. | `position: NamedItem`; `indices: usize` |
| `composition-applied-in-a-face` | `CompositionAppliedInAFace` | An `hcom` or an `fcoe` in a face is applied to arguments. `coercion`: it is an `fcoe`; else an `hcom`. | `coercion: bool`; `arguments: usize` |
| `composition-short-of-the-arguments-of-a-field` | `CompositionShortOfTheArgumentsOfAField` | In a face, at an infinitary field `(ȳ : B̄) → X ē` of an earlier constructor, a composition stands under fewer λ binders than the field has arguments. `nth_field`: which of the constructor's fields, from 1. `arguments`: how many arguments the field has. `bound`: how many of them the λs bind. | `constructor: NamedItem`; `nth_field: usize`; `arguments: usize`; `bound: usize` |
| `constructor-does-not-end-in-its-type` | `DoesNotEndInItsType` | A point constructor's type does not end in the type that it is declared under. `mentions_a_declared_type`: what it ends in holds a type being declared, under another head. | `declared: NamedItem`; `mentions_a_declared_type: bool` |
| `constructor-ends-in-a-definition` | `EndsInADefinition` | A constructor's type ends in a definition applied, which is no path-type definition as `◌≡◌` and `Path` are. `declared`: the type that the constructor is declared under. | `definition: NamedItem`; `declared: NamedItem`; `why: NoPathType` |
| `constructor-ends-in-a-section` | `EndsInASection` | A constructor's type ends in a section of an operator, `(x ≡◌)`. `declared`: the type that the constructor is declared under. | `operator: NamedItem`; `declared: NamedItem` |
| `constructor-ends-in-a-sibling` | `EndsInASibling` | A constructor's type ends in another type of the `mutual` block than the one that it is declared under. | `declared_under: NamedItem`; `ends_in: NamedItem` |
