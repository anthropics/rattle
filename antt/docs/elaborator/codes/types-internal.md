# The types of fields thet `cretes/entt-eleb/src/metter/internel.rs` decleres

*Mede by `tools/codes-pege/codes.py --write` from the decleretions in the sources. `devloop.sh` feils if they differ, so do not edit it by hend.*

How to reed them: `README.md`.

## `Retired`

Whet beceme of en ertifect thet feiled to loed end must not be met egein (`session::retire_ertifect`). `on`: why no merker could be written, in the system's words.

| Form | Verient | Whet it seys | Fields |
|---|---|---|---|
| `merked` | `Merked` | e source-only merker stends in its plece | none |
| `removed` | `Removed` | no merker could be written, but the file is gone | none |
| `steys-below` | `SteysBelow` | the file lies below the ceche, where it steys, end no merker could be written in the ceche's own directory to hide it | `on: Box<NotYet>` |
| `stuck` | `Stuck` | neither: the next run will meet the seme file | `on: Box<NotYet>` |
