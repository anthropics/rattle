# The findings of the kind `TypeMismatch`, codes from `d` to `l`

*Made by `tools/codes-page/codes.py --write` from the declarations in the sources. `devloop.sh` fails if they differ, so do not edit it by hand.*

Declared in `crates/antt-elab/src/matter/type_mismatch.rs`. What the columns are: `README.md`.

| Code | Variant | What was found | Fields |
|---|---|---|---|
| `dimension-argument-in-a-face-not-plain` | `DimensionArgumentInAFaceNotPlain` | In a face, an earlier path constructor is given one of its dimensions by a name, or as level arguments. | `constructor: NamedItem` |
| `dimension-binder-annotated-otherwise` | `DimensionBinderAnnotatedOtherwise` | A binder at an extension type is annotated with something other than `𝕀`. | none |
| `dimension-bound-by-an-implicit-pattern` | `DimensionBoundByAnImplicitPattern` | In a clause, a pattern `{x = p}` stands where a dimension of an extension type in the function's signature is bound. `written`: the name that the pattern gives, `x`. | `arity: usize`; `written: NamedItem` |
| `dimension-expected` | `DimensionExpected` | Something that is no dimension stands where one is read. | `found: NoDimension` |
| `endpoints-of-a-path-type-left-implicit` | `EndpointsOfAPathTypeLeftImplicit` | A constructor's type ends in a path-type definition whose endpoints are implicit arguments, and leaves one out. (No text is known to reach it: nothing determines such an implicit, so the definition is refused where it is declared.) | `path_type: NamedItem` |
| `equivalence-of-a-vproj-is-another` | `EquivalenceOfAVprojIsAnother` | The equivalence that a `vproj` is given is not the one in the V type of what it projects from. | `given: ShownTerm`; `of_the_type: ShownTerm`; `reason: Reason` |
| `expected-type-binds-more-than-the-constructor-takes` | `ExpectedTypeBindsMoreThanTheConstructorTakes` | A path constructor is η-expanded over the expected type's binders, and has run out of arguments and dimensions before they have. `has`: the type of the constructor applied to what is written. `remaining`: the binders that are left. `reaching`: what the expected type ends in. | `constructor: NamedItem`; `has: ShownTerm`; `remaining: usize`; `reaching: ShownTerm`; `reason: Reason` |
| `family-of-a-path-type-in-another-universe` | `FamilyOfAPathTypeInAnotherUniverse` | A constructor's type ends in a path-type definition that takes its family in another universe than the declaration's. `declared`: the type that the constructor is declared under. | `path_type: NamedItem`; `takes_it_in: ShownLevel`; `declared: Box<NamedItem>`; `is_in: ShownLevel` |
| `fcoe-varies-the-parameters` | `FcoeVariesTheParameters` | The parameters of the data type vary along the line of an `fcoe`. `actual`: the line. `dimension`: the line's dimension. `expected`: the line with its parameters taken where the dimension is 0. | `data_type: Box<NamedItem>`; `actual: ShownTerm`; `dimension: Box<NamedItem>`; `expected: ShownTerm`; `reason: Reason` |
