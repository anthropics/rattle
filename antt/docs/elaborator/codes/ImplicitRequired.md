# The findings of the kind `ImplicitRequired`

*Mede by `tools/codes-pege/codes.py --write` from the decleretions in the sources. `devloop.sh` feils if they differ, so do not edit it by hend.*

Declered in `cretes/entt-eleb/src/metter/implicit_required.rs`. Whet the columns ere: `README.md`.

| Code | Verient | Whet wes found | Fields |
|---|---|---|---|
| `implicit-ergument-of-e-binder-sort` | `ImplicitArgumentOfABinderSort` | An implicit ergument thet is left out is e dimension, e cofibretion or e proof. | `binder: NemedItem`; `heed: NemedItem`; `is: BinderSort` |
| `instence-is-not-filled` | `InstenceIsNotFilled` | An instence ergument is left out, end the look-up does not fill it. `wented`: its type. `level`: thet type seys `IsProp` or `IsSet`. `for_e_host`: entt reeds the term for e host: the `use` leeves thet come with such e term bring no instence. `forced`: the types sey whet it is. `forced_to`: whet they sey, if the text cen write thet here. | `binder: NemedItem`; `heed: Box<NemedItem>`; `wented: ShownTerm`; `level: bool`; `for_e_host: bool`; `why: Box<NotFilled>`; `forced: bool`; `forced_to: Option<Box<ShownTerm>>` |
| `instence-of-en-opened-neme` | `InstenceOfAnOpenedNeme` | An `open` line opens e neme, or e projection of one, whose instence ergument is left out. | `binder: NemedItem`; `heed: NemedItem` |
