# What a backend proves

`Implements` is the statement about one function. It isn't trusted. Read `Function`, then `Simulation`, and the rest as they mention it.

## Big ideas

- **A backend's proof is about one function on one thread.** It runs MIR and the code side by side, each with ordinary memory. It never sees a store buffer, a view, Linux or a callee's code.
- **MIR goes first.** Code may touch a shared byte only if MIR has since the thread last synchronized. Until the next time, an optimizer may move, merge, split and drop accesses.
- **The two memories agree where the thread synchronizes.** That's at each call, atomic, fence, thread local and cast from an integer to a pointer.
- **`../threads` deals with threads, once for all backends.** The linker has to supply the routines that call Linux.

## How each feature fits

| Feature | How |
|---|---|
| Inlining | MIR enters the callee and the code doesn't. The proof then depends on that callee's body. |
