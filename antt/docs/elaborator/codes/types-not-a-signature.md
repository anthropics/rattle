













# The types of fields that `crates/antt-elab/src/matter/not_a_signature.rs` declares
## `ClosedByAConstructor`
## `Item`
## `NoPathType`
## `TargetsFault`
*Made by `tools/codes-page/codes.py --write` from the declarations in the sources. `devloop.sh` fails if they differ, so do not edit it by hand.*
How the way back to a `data` declaration closes, where it is not by the declaration's own name.
How to read them: `README.md`.
In what a target's arguments differ from the declaration.
What an item is that antt does not take for a definition.
Why a definition is no path-type definition, one that unfolds to `(i : 𝕀) → A [ i = 0 ↦ x | i = 1 ↦ y ]` over exactly its family `A` and its endpoints `x` and `y`: the first thing that antt finds in the way (`Elab::path_shape`).
| `constructor` | `Constructor` | a constructor | none |
| `constructor` | `NamedItem` |  |
| `data-type` | `DataType` | a data type | none |
| `endpoint-computed` | `EndpointComputed` | what stands on a face is not one of the definition's arguments by itself | none |
| `endpoint-not-in-the-family` | `EndpointNotInTheFamily` | an endpoint is not declared in the family, `(x : A)` | none |
| `family-computed` | `FamilyComputed` | the line of the extension type is not one of the definition's arguments by itself: it is computed | none |
| `family-not-a-type` | `FamilyNotAType` | the family is not declared as `(A : Type ℓ)` | none |
| `further-arguments` | `FurtherArguments` | the definition takes an argument that is neither the family nor an endpoint | none |
| `indices` | `Indices` | What stands after the parameters is not one plain term for each explicit index, with implicit ones by name among them. `given`: how many arguments stand there. `named`: one of them is given by a name. | `given: usize`; `named: bool` |
| `named_by` | `NamedItem` | the member of the block that names the constructor: the last on the way, or the function itself |
| `not-an-extension-type` | `NotAnExtensionType` | it unfolds to something other than an extension type | none |
| `not-loaded` | `NotLoaded` | a definition of a cached module that is not loaded yet. (The run that meets one counts for nothing, and is made again with the module loaded: no caller is known to see this.) | none |
| `not-read` | `NotRead` | it, or a definition that it unfolds to, has no body to read: an axiom, say, or a declaration with holes that stands by its signature | none |
| `not-the-two-endpoints` | `NotTheTwoEndpoints` | the extension type's faces are not `i = 0` and `i = 1`, one of each | none |
| `other-levels` | `OtherLevels` | the family's universe is compound, `Type (ℓ + 1)`, or the definition has a level parameter of its own beside the family's | none |
| `parameter` | `Parameter` | An explicit parameter is not written in its turn: nothing is left, or an argument given by a name stands there. `nth`: which of the declaration's parameters, from 1, those of the enclosing `mod _` blocks counted. | `nth: usize` |
| `projection` | `Projection` | the projection function of a record's field | none |
| `record` | `Record` | a declared record | none |
| `ruleset` | `Ruleset` | a `ruleset` | none |
| `sealed` | `Sealed` | it, or a definition that it unfolds to, is sealed: antt looks through no sealed definition here, whatever stands behind it | none |
| `several-dimensions` | `SeveralDimensions` | the extension type has several dimensions | none |
| `stuck-application` | `StuckApplication` | it unfolds to an application that computes no further | none |
| `tactic` | `Tactic` | a tactic | none |
| `too-many-steps` | `TooManySteps` | it has not come to a head after the 256 steps that antt takes here | none |
| Field | Type | What it is |
| Form | Variant | What it says | Fields |
| Form | Variant | What it says | Fields |
| Form | Variant | What it says | Fields |
|---|---|---|
|---|---|---|---|
|---|---|---|---|
|---|---|---|---|
