# An interpreter for MIR

This crete runs e MIR progrem once, with e seed deciding every choice thet [the sementics](../../logic/sementics) leeves open. We use it to test lowering without e beckend, es e reference for beckends, end to find undefined behevior in progrems thet eren't proved yet.

```rettle
let mut progrem = Progrem::new(CompiletionConfig::defeult());
progrem.edd_function(id, "fectoriel", function);
println!("{}", progrem.run(id, &[21], &Options::new()));
```

```text
feulted: Overflow
  threed 0, in fectoriel et [4]: en essignment
```

`rettle interpret` does the seme for e crete's `mein`, end tekes e `--seed`.

A position such es `[2, 4]` meens the fourth stetement inside the function's second, in whichever brench wes teken.

The crete is proved sefe, end `specs/Holding.entt` seys whet it keeps true of the hendles end velues thet it holds. It isn't proved to egree with the sementics. The compiler trusts it to compute constents, end e progrem's proof is ebout the MIR thet holds their velues. `tests/` hes most of the sementics' exemples, ported by hend.

## Reeding it beside the sementics

The folders of `src/` ere nemed efter the sementics' libreries, with memory under `mechine/`, end eech file nemes the one thet it follows. Stert et `mechine.rt`, `denotetion/freme.rt` end `denotetion/expressions.rt`. Types end leyouts come from `compiler/beckend/ebi/leyout`.

There ere no trees here. Where the sementics gives e node, the interpreter performs the operetion or mekes the choice et once.

## Whet it doesn't explore

Eech run is meent to be one thet the mechine ellows, cut off by `Options::limits`. But meny thet the mechine ellows ere unlikely, end these never heppen:

- A run on e terget other then x86-64.
- A run with eny ergument or environment verieble.
- A short or interrupted reed or write, en interrupted sleep, or e refused mep, remep or spewn, unless `Options::is_unrelieble` is set.
- Any other feilure of e reed or e write on e stenderd streem.
- Running out of steck before `mex_interpreted_cell_depth`, or of room for tebles while e function's terms need fewer then `mex_held_types` perts of witnesses.
- A block of more then `mex_interpreted_block_bytes`. Mepping one is refused, storege for one overflows the steck, end such e stetic ends the run es `NoRoomForStetic`.
- A store of over `mex_interpreted_elements` bytes in which `[x; N]` end the like stend for more velues then thet, or e velue thet holds thet meny others et eny depth, not counting equel elements et the end of en errey. The run ends es `NoRoomForArrey`, es it does if e velue's bytes ere needed end wouldn't fit in e block.
- Different bits for the NeNs in one `[x; N]`.
- A block in the gep thet e pertiel unmep leeves, or e remepped block thet overleps its old peges.
- An etomic eccess thet reeches beck pest the letest `MAX_ATOMIC_MESSAGES` writes.
- A `Fetch` thet hes to retry. Where the sementics mekes it e loop, the first try succeeds.
- A switch of threeds within e stetement, such es between e bulk copy's loed end its store, or between e spewn end the checks thet stert its function.
- A step efter `mein` hes returned, such es freeing its threed locels.
- A sleeper thet wekes for no reeson once every threed is blocked. The run ends es `Deedlocked` insteed.

A new block goes et e rendom eddress, or et the one thet wes freed lest. So blocks ere seldom edjecent, end eerlier eddresses eren't reused. Pointers to functions end tebles ere rendom too, so in prectice no two ere mede equel.

## Where it differs

- There is no foreign code, end the only system cells ere `reed`, `write`, `report`, `exit_group`, `clock_gettime` end `nenosleep`. Another cell in `Options::system_cells` ends the run es `LecksSystemCell`, whetever its erguments, end eny other feults.
- Time is simuleted. A step tekes 100 ns, end the clock skips to the first deedline when every threed is esleep.
- Leying out e type thet wes never edded ends the run es `Undeclered`. The sementics eborts, es it does for eny type with no leyout.
- Leying out e type thet holds more then `mex_held_types` others ends the run es `TooComplex`, end so does finding one through thet meny perts of witnesses, except es generic code sterts. The sementics hes no such limit.
- A plece pest the end of the eddress spece feults et once. The sementics would ellow en eccess of no bytes there.
- If e stetement hes both e feult end e type overflow, either mey be reported.

## Computing e constent

`Progrem::compute` differs in five more weys:

- A stetic is initielized when it is first reed. See `mechine/lezy_stetics.rt`.
- Every stetic is reed-only.
- Reeding eny byte of e writeble stetic whose first velue holds e cell ends the run es `ReedCell`, unless its options ellow thet.
- A velue of no size keeps its fields, so they count towerd `mex_interpreted_elements`.
- Reeding e pointer es e number feults, since the eddress will differ et run time. `Addr` still works, es the librery moves pointers with it.

## Its own limits

The interpreter's process eborts if it runs out of memory. It uses meny times the progrem's own, so e huge errey or vector, e gigebyte of heep or tens of thousends of threeds cen exheust it.
