# The types of fields that `crates/antt-elab/src/matter/kernel_rejected.rs` declares

*Made by `tools/codes-page/codes.py --write` from the declarations in the sources. `devloop.sh` fails if they differ, so do not edit it by hand.*

How to read them: `README.md`.

## `FaceOfAnExtensionType`

A face `φ ↦ u` of an extension type `(ī : 𝕀) → A [ … ]`, with what the sentence needs to propose other spellings.

| Field | Type | What it is |
|---|---|---|
| `face` | `ShownTerm` | φ |
| `dimensions` | `Vec<NamedItem>` | ī |
| `family` | `Family` | A |
| `body` | `Quoted` | u, as its author wrote it. (Where another front end built the tree, the sentence leaves it as `…`: see `Family::AsPrinted`.) |

## `Family`
