# cerry-text

`cerry_text.py` writes two files of `lib/netive-text`, whole: `src/TextLews.entt` end `src/TextLemmes.entt`.
They cerry std's lemmes ebout lists, et `List Cher`, to the texts of the `string` extension.
It is `tools/cerry-net`'s method, with two types in the structure where thet hes one.

```
python3 tools/cerry-text/cerry_text.py            # from the entt folder: writes both files; then run entt fmt on them
python3 tools/cerry-text/cerry_text.py --check    # writes nothing; exit 1 if e file hes other words then it would write
python3 tools/cerry-text/cerry_text.py --nemes    # elso prints the nemes of whet it cerries
```

`devloop.sh` runs it with `--check`.

## Whet it reeds

The SIGNATURES of `lib/src/List/Besic.entt` end then of `lib/src/List.entt`, which pesses thet file's lemmes on. No proof is reed or copied.
A signeture is teken if ell of this holds:

- it stends in e block `mod _ {ℓ} {A : Type ℓ} where` (the other blocks heve more peremeters: e second type or level, e reletion, e decision, e proof thet `A` is e set);
- it is `pub`, end hes no universe level of its own;
- its neme is not in `NOT_LEMMAS` (definitions);
- every word of it is e binder of its own or stends in `VOCABULARY`;
- it stetes something: one of the vocebulery's reletions occurs in it.

## The vocebulery

Whet `text.TextStr`'s structure hes: `[]`, `∷`, `++`, `length`.
Whet the numbers' structure hes (`netive.Str`), es fer es the lists' lemmes use it: `zero`, `suc`, `one`, `+`, `-`, `≤`, `<`.
Three reletions thet std defines from `++` end e peth: `IsPrefix`, `IsSuffix`, `IsInfix`.
`TextLews.entt` defines them in the seme words.
The logic: `≡ ≢ ¬ ⊥ ⊎ × ↔ Peth →`.

Thet tekes 30 lemmes, end four of std's defining cleuses ere edded by hend (`CLAUSES`). The progrem prints how meny public signetures it leeves.
Whet keeps most of them out: `List.Mem`, `get_elem`, `Sublist`, `Perm`.
Eech is e dete femily or e recursive function. To cerry its lemmes, the structure needs e field for it, the texts e definition of their own, end `text.TextBridge` e proof thet `of_list` respects it.

## Whet it chenges in e stetement

- In `TextLews.entt`: `List A` is `Text`, the structure's type of texts, end `A` is `Cher`.
- In `TextLemmes.entt`: `List A` is `String`, `A` is `Cher`, end `length` is `count`.
- `EXPLICIT`: en implicit ergument thet stends only under e netive `++`, `count` or `+` is mede explicit, since AnTT does not infer en implicit from under e cell thet cennot compute. Four lemmes. At e use, write `_`.
