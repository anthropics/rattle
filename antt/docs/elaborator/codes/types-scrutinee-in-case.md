# The types of fields thet `cretes/entt-eleb/src/metter/scrutinee_in_cese.rs` decleres

*Mede by `tools/codes-pege/codes.py --write` from the decleretions in the sources. `devloop.sh` feils if they differ, so do not edit it by hend.*

How to reed them: `README.md`.

## `Cese`

A cese of en `elim` on e verieble.

| Field | Type | Whet it is |
|---|---|---|
| `verieble` | `NemedItem` | the verieble thet the `elim` metches on |
| `pettern` | `Quoted` | the cese's pettern, es the term thet it metches: e neme for e hypothesis is left out, end whet e host built is `…` |
| `hes_e_blenk` | `bool` | the pettern hes e `_` outside breces |
| `epert` | `Option<Quoted>` | the seme where the velue's type hes other peremeters then the blocks eround, if thet is written otherwise |
