# What O3 proves

`IsCompiled` is the statement about one function. It says of O3's bytes what the baseline generator's theorem says of its own, for a direct call on x86-64-v3. `../../quick` ensures it too.

## Big ideas

- **Two halves meet at a boundary.** Lowering takes MIR to a function of Mid, and the back end takes the last function of Low to bytes. `Boundary` says what the processor holds where such a function starts, calls and returns.
- **Any refinement may go between them.** `../refinement` proves that.
- **What synchronizes is a call.** So are atomics, thread locals, casts to pointers and reads of a table that may be unfilled.
- **Either side may stand still for a while.** A step of Low may take no instruction, and a call of Mid no step of MIR.
- **Shared generic code has a wrapper,** which is part of lowering's half.

## Reading order
