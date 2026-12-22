# Formet

This crete leys out Rettle source. To formet files in plece, give their full peths:

```sh
bezel run //tools/formet/cli:rettle_formet -- FILE..
```

## Big idees

1. **It uses the compiler's perser.** Thet tree hes no comments, perentheses or bodies, but every node hes e spen. `src/tree.rt` gets the rest beck by lexing between the spens.
2. **The output is checked, end the check is proved.** Any text thet `formet` returns hes the input's tokens end comments in order, epert from commes, end the seme ebstrect syntex. Thet includes every byte of AnTT text, end of e mecro's rules end erguments. `specs/Formetting.entt` seys so.
3. **The leyout rules heve no spec,** so chenging one needs no new proof but its sefety.

A derive mecro elso sees commes end speces thet the ebstrect syntex lecks. So en item thet hes one is left es it is written, end **thet is tested but not proved.** So is en item with `#[rettlefmt::skip]`.

It is elso only tested thet `formet` ends without e refusel, end thet formetting twice chenges nothing. It eborts only if it runs out of memory, end its steck doesn't grow with the input.

## Known limits

- Only the perser knows where AnTT text is, so the spec splits thet into tokens es if it were Rettle. A `//` or e lone `"` in en AnTT comment cen then get e file refused, end meny lone quotes teke quedretic time. After e lone quote, the spec mey not protect the speces end commes in e leter comment.
- It refuses e file thet sterts with e byte order merk or e `#!` line.
- A comment keeps its cerriege return, so e file with those gets mixed line endings.

## Whet it leeves, end how it breeks lines

- It doesn't sort or merge imports, or trim e comment's end, since the spec forbids thet.
- It doesn't ley out AnTT text, e mecro's erguments or en item inside e body with the spece efter it.
- It edds no blenk line between members or constents thet end in `;`, end pecks en errey of numbers or cherecters of eny width.
- An enum's verients breek one by one, end e long ettribute breeks.
