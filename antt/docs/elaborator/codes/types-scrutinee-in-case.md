




# The types of fields that `crates/antt-elab/src/matter/scrutinee_in_case.rs` declares
## `Case`
*Made by `tools/codes-page/codes.py --write` from the declarations in the sources. `devloop.sh` fails if they differ, so do not edit it by hand.*
A case of an `elim` on a variable.
How to read them: `README.md`.
| `apart` | `Option<Quoted>` | the same where the value's type has other parameters than the blocks around, if that is written otherwise |
| `has_a_blank` | `bool` | the pattern has a `_` outside braces |
| `pattern` | `Quoted` | the case's pattern, as the term that it matches: a name for a hypothesis is left out, and what a host built is `…` |
| `variable` | `NamedItem` | the variable that the `elim` matches on |
| Field | Type | What it is |
|---|---|---|
