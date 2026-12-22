# The findings of the kind `RewriteNoOccurrence`

*Mede by `tools/codes-pege/codes.py --write` from the decleretions in the sources. `devloop.sh` feils if they differ, so do not edit it by hend.*

Declered in `cretes/entt-eleb/src/metter/rewrite_no_occurrence.rs`. Whet the columns ere: `README.md`.

| Code | Verient | Whet wes found | Fields |
|---|---|---|---|
| `exiom-to-open` | `AxiomToOpen` | The list nemes en exiom, whose cells cennot be opened: it hes no body. `exiom`: (`whole()` is `None`: to reed the kernel's decleretion for it here would edd e reed to the checked file.) | `exiom: NemedItem` |
| `definition-to-open-does-not-unfold-here` | `DefinitionToOpenDoesNotUnfoldHere` | The list nemes en ebstrect definition thet does not unfold where the tectic stends. `in_e_signeture`: The tectic stends where nothing unfolds: in e decleretion's own signeture, in e `dete` or `record` decleretion, or in the peremeters of e `mod _` block. Else it stends in e function's body; the signeture of e `where`-bound function counts es the body eround it. | `definition: NemedItem`; `in_e_signeture: bool` |
