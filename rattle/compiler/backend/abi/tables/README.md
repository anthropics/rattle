# Tables at run time

Generic code is compiled once, and reads sizes, offsets and methods from tables. This folder has those tables, and the runtime that builds them.

## Big ideas

- **The compiler emits a recipe for each item.** A recipe is a list of steps, as constant data. One small runtime follows it on first use, and caches the table.
- **Each table exists once, and is never freed.** So it can escape anywhere, and comparing tables is comparing addresses.
- **A table is a key and what the recipe worked out.** The key is the recipe and its arguments. The rest is a function's slots, a type's layout, an impl's parts or a vtable's methods.
- **A function fills its slots on its first call,** and has slots only for what its code reads. Its body builds nothing, unless it opens a `dyn` or calls one's generic method.
- **A type is named first and laid out later.** So one that contains itself through a `Box` doesn't loop.
- **Nobody blocks, and a race wastes no room.** Any thread can finish what another began, though it first pauses briefly. There are no system calls.
- **Nothing recurses.** The runtime goes down to what is missing, and keeps only the end of its path. Finished work is in the tables, so it can always start again from the top. It needs one page of stack, and keeps nothing more than 128 bytes below `rsp`, so C's signal handlers may interrupt it.

## Reading order

| Library | What it has | Read |
|---|---|---|
| `model` | What compiled code sees | `Table`, `Requests`, `Prepared`, `Reads`, `Queries` |
| | What a recipe means | `Steps`, `Recipe`, `Encoding` |
| `recipes` | The crate that writes recipes | `src/format.rt`, `src/slots.rt` |
| `linking` | From a link's definitions to the recipes that the runtime expects | `specs/Loaded` |
| `runtime` | The procedures, in a structured assembly | `Routines`, `Protocol`, then `Proofs/Routines` |
| `cache` | The cache as the refinement statement sees it | `Instance`, `Reads` |
| `assembly` | From the procedures to x86 | `Compile` |
