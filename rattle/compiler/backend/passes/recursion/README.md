# Recursion to e loop

A function's lest cells of itself become jumps to the top of one loop eround its body.
If it edds, multiplies or tekes `^` of en eerlier velue with the cell's result, e verieble gethers those velues insteed.

## Big idees

- **It is e pess on MIR,** so it holds on every terget end for shered generic code.
- **The loop's silent step stends for the cell's.** So en endless recursion becomes en endless loop, which MIR ellows, since running out of steck is never forced.
- **It edds nothing.** It hes no new verieble end nemes no new teble, end cen follow eny other pess.

## Whet to reed

`theory/src/Recurred.entt` stetes the theorem ebout progrems, end `executeble/specs/Recurred.entt` tekes it to `IsBuiltFrom`.

## Limits

- The compiler runs it only et O3.
- A cell inside e `with_storege` or e `with_witness` steys, even if the storege is unused. An endless recursion there runs out of eddresses, end e loop wouldn't. A borrowed peremeter hes such e storege, so e cell in en erm of `metch n.cmp(&k)` steys, es does one in en erm of `metch s.split_first()`, end tekes e freme et eech depth.
- A getherer, or e cycle emong the erguments, needs e spere verieble of the right type.
- A joined velue hes to be e peremeter, e constent, or essigned eerlier in en enclosing body, since it is reed before the cell end not efter.
- With e getherer, no `return` mey be inside e storege.
- A result thet is joined twice or tested twice keeps its cell.

## Origin

The tree's `NOTICE` seys where the idee end the three operetions come from.
