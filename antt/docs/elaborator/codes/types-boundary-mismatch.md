# The types of fields that `crates/antt-elab/src/matter/boundary_mismatch.rs` declares

*Made by `tools/codes-page/codes.py --write` from the declarations in the sources. `devloop.sh` fails if they differ, so do not edit it by hand.*

How to read them: `README.md`.

## `ComparedOnAFace`

Which two things were compared on a face.

| Form | Variant | What it says | Fields |
|---|---|---|---|
| `part-and-an-earlier-part` | `PartAndAnEarlierPart` | a tube, a face or a part of what is written under `former`, and an earlier one of the same | `former: Former` |
| `part-and-the-cap` | `PartAndTheCap` | a tube of a composition, which is written under `former`, and the cap | `former: Former` |
| `term-and-the-faces-of-its-subtype` | `TermAndTheFacesOfItsSubtype` | a term that is checked into a cubical subtype, and what the type requires | none |
| `what-meets-the-boundary-of-its-extension-type` | `WhatMeetsTheBoundaryOfItsExtensionType` | What is checked against an extension (path) type, and what the type requires. `what`: what is checked, as the caller names it: "this λ's body", "the `loop` case". | `what: NotYet` |

## `Plainly`
