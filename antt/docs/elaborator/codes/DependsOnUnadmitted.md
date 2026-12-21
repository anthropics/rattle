# The findings of the kind `DependsOnUnadmitted`

*Made by `tools/codes-page/codes.py --write` from the declarations in the sources. `devloop.sh` fails if they differ, so do not edit it by hand.*

Declared in `crates/antt-elab/src/matter/depends_on_unadmitted.rs`. What the columns are: `README.md`.

| Code | Variant | What was found | Fields |
|---|---|---|---|
| `data-type-of-a-constructor-not-admitted` | `DataTypeOfAConstructorNotAdmitted` | A constructor is used whose data type was not admitted. `one_of_several`: several data types declare a constructor of this name, and this one was not admitted. | `constructor: NamedItem`; `data_type: NamedItem`; `one_of_several: bool` |
