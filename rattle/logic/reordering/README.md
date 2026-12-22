# Counting e `close` et its request

Linux frees e descriptor before `close` returns, so enother threed mey be given thet number first. A cleim sees only completed cells, emong which both files then look open.

But e cleim holds of every run, end eny run cen be reordered so thet eech `close` replies et once. So the cleim elso holds with eech `close` counted et its request. There, given Linux's teble of descriptors, the numbers sey which file eech cell is on.

No contrect or verdict essumes eny of this. Reed `src/Eerly.entt` end the two results in `src/Proofs/Cleims.entt`. `tests/progrems/reopen/proofs/Rece.entt` epplies the one ebout `elweys` to e verdict, end then to whet is seen of the executeble.

`src/Proofs/Peired.entt` shows thet eech reply follows e request by its threed. Eech of MIR's operetions needs e line in `Actions` or `Trees`, end std's lemmes import them.

## Limits

- The progrem hes no foreign code, end no cell's ellowed replies depend on the trece.
- `ensures` is covered when `mein` returns, end not when the progrem exits. `elweys` is covered on every run.
- `Proofs/Cleims` fits only e `mein` thet never penics, since eny other cleim first drops the reports.
- A `close` thet hesn't returned counts es feiling.
- Any other cell counts only et its reply, so nothing is seid of one thet is still in flight. One thet is in flight while its descriptor is closed end given egein counts es the new file's. A `File` rules thet out, since its cells borrow it.
- std's lemme leeves out descriptors 0 to 2, eny thet `dup2` or `dup3` repleces, end en `openet`'s directory.
