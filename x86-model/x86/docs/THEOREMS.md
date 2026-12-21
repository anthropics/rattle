# Limits of the theorems

`../README.md` lists the theorems. They are about the model; `CLAIM.md` relates the model to chips.

None says what a particular instruction does, nor that floating-point rounding is IEEE 754's. `RunsAreEx86`, `ProfileMonotone` and `InterpreterExact` hold for any instruction cycle, and `MemoryIsEx86` and `Ex86IsTso` are about memory alone. That steps keep `Regs.consistent` is tested, not proved.

## Memory order

- No theorem says that the machine reaches what the reference allows. All would hold if each fetch or jump waited for an empty buffer; `../example/` shows that a fetch does not.
- `RunsAreEx86` says nothing of what code fetches and page walks read, or of bytes that a page walk or an implicit update writes: of a descriptor, a leased control structure or a guest's interrupt requests. At the start no processor may hold bytes read ahead, or be about to miss a flag in the bytes compared. For other starts, and for processes, use `MemoryIsEx86`.
  - It takes each processor's events in the order they were issued, each piece of a torn access as an event, and a cache flush as the fence it made.
  - Stores and fences still buffered at the end may be missing from the reference's run. A store may be issued there, and land, earlier or later among the events of other agents.
  - So a load after a device's interrupt is not shown to see the device's store, unless the theorem is applied from a point in between. On AMD another processor may hold bytes read ahead at every such point.
  - A load answered by read-ahead, which carries the label `early`, keeps its place among the loads, stores, updates, fences, port accesses, faults and interrupts of its processor. It may pass others, such as APIC and MSR accesses, shootdowns and switches between host and guest. In the reference's run it may come earlier among the events of other agents, and so may LFENCE.
- The first half of `MemoryIsEx86` can be applied one step at a time. Then the reference serves no event before memory does, but it may serve buffered ones later. The second half needs two choices that both vendors' profiles allow (not proved here), so it leaves out `Profile.strict`, which is stricter than the reference.
- `Ex86IsTso` compares each agent's accesses and the final values, not how the agents interleave. It does not say that adding SFENCE or LFENCE leaves the outcomes unchanged. A byte used at two widths cannot be in a cell. It covers finite runs that start and end with empty buffers.
- Nothing here states that runs of `x86` are x86-TSO; deriving it from `RunsAreEx86` and `Ex86IsTso` is left to the client. No outcome of a program is proved forbidden.

## The encoder

- The theorems speak of decoding only: an instruction may still fault, or act differently on another vendor. Bytes whose decoding depends on a choice do not count.
- They are about `decodeBytes`: that a fetch of these bytes gives the instruction, and how long an encoding is, are left to the client. `Wp.cycle` in `../../x86-demo` does the first for one thread of a process.
- The encoder takes its features, W rules and displacement scales from the decoder's, so a mistake made in both would pass the proofs. Nor do they cover bytes that it never writes, such as most prefixes that change nothing, or which bytes are refused, or which `Dialect` a fetch uses. For all these the evidence is XED and the chips.
- That `encodings` includes the shortest bytes that decode to the instruction is tested, not proved. It does not for UD2 in 64-bit mode: it lists `0F 0B`, though `D6` (UDB) decodes to it too.
- `decodeBytes` reads bytes for one processor, and odd prefixes as tested chips do. A checker of untrusted code should also ask that the bytes be among the `portableEncodings` of the instruction. This refuses some bytes that GCC and Clang emit: NOPs of 10 bytes or more, `rep ret` and padded sequences for thread-local storage.
- The syntax omits the operands of Key Locker instructions other than LOADIWKEY, so the encoder writes fixed ones: register 0, or memory at RBX.
- For a numeric x87 instruction the caller gives the opcode and ModRM bits, and the encoder has no bytes for other values. In 64-bit mode without `Dialect.allSegments` an address names FS, GS or the `usualSeg` of its base. `baseline` has only the features listed: give it `Feature.basic` for x86-64.

## Statements about runs

