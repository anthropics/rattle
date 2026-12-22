










# The types of fields that `crates/antt-elab/src/matter/constructor_of_wrong_type.rs` declares
## `EndsIn`
## `Owners`
## `TheTwoTypes`
*Made by `tools/codes-page/codes.py --write` from the declarations in the sources. `devloop.sh` fails if they differ, so do not edit it by hand.*
Binders of the expected type were peeled for the constructor's missing fields.
How to read them: `README.md`.
It holds `Vec<NamedItem>`, and the report writes it as that.
Of a pattern's constructor that is none of the type's: the type that is matched on, and the data types to which the candidates do belong.
The data types that declare the candidates of a constructor's name, in the order of their whole names; none, if none of them is admitted.
| `belong_to` | `Vec<NamedItem>` | the data types to which the candidates belong, by their names, each once; none where none was admitted |
| `data_type` | `Option<NamedItem>` | the data type that the expected type ends in, where its declaration can be read |
| `matched_at` | `ShownTerm` | the type that is matched on, as the text has it |
| `quoted` | `bool` | it is written otherwise than by the data type's bare name: so the sentence quotes it |
| `reason` | `Reason` | what of the quoted type's names the text cannot write |
| `refl_at_a_path` | `bool` | the expected type is a path's, and the constructor is `Prim.refl` |
| `spelled_alike` | `bool` | one of those is another data type that is spelled as the one that is matched on |
| Field | Type | What it is |
| Field | Type | What it is |
|---|---|---|
|---|---|---|
