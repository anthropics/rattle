# What the compiler proves

Rattle's contracts are proven about MIR, but we ultimately care about the executable. This folder defines `IsCompiledFrom`, the theorem that each backend's source proves about a verified build's executable, which carries those contracts down to a process on our model of x86-64 and Linux.

## The theorem

Every fair run of the executable corresponds to a fair run of its MIR, unless the process is killed. Each thread makes the same system calls (apart from the runtime's own for memory, threads, and waiting), requests and replies come in the same order, and both runs end the same way. Since runs can be infinite, this preserves termination and deadlock freedom along with safety, though an overflow counts as terminating.

The theorem only applies to programs whose MIR can't fault, which is what verifying a program establishes, and it doesn't cover programs with foreign code.

## Limits

- **Overflows**: The executable may abort for lack of stack at any call, or for lack of room for generic code's tables. An executable that overflows immediately therefore satisfies the theorem, and only running it shows that it doesn't.
- **Memory and threads**: Linux may refuse a request for either one. The theorem bounds how much the executable asks for, but only as totals over the whole run.
- **Signals**: The process may be killed at any time, and `main`'s `ensures` says nothing about that. Its safety properties hold until it dies for signals like `SIGKILL` and `SIGTERM`, but only until the signal is sent for some others, such as `SIGQUIT` in a program with threads.
- **System calls**: The theorem describes the calls that a program makes and not their effect on the world, such as what a file ends up containing. A call may also hang, unless the claim assumes that it returns.
- **Time**: Nothing bounds how long the executable takes.

## What is assumed

We trust the model of x86-64 and Linux, whose Lean version is tested and assumed to match the antt version that we use. It has a few known or suspected bugs and misses some rare executions. The theorem also makes assumptions about its environment, including:

- The processor is x86-64-v3, with AVX-512 if the build asks for it, the kernel behaves as Linux 6.18 intends, and neither one has bugs.
