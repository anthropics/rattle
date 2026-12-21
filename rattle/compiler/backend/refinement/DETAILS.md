# What the compiler proves

Contracts are proved of MIR. `IsCompiledFrom` says what the compiler has to prove of an executable, so that those contracts hold of it too.

## Big ideas

- **Every fair run of the executable looks like a fair run of its MIR, unless it is killed.** Each thread, numbered as it starts, makes the same system calls. Requests and replies come in the same order, and the runs end the same way. Runs may be endless, so this keeps termination and deadlock freedom. MIR also explains every state of every run, so it keeps safety.
- **The world may send a fatal signal at any time, but never has to.** That is `SIGKILL`, or one that kills by default and that no fault raises, such as `SIGTERM`, `SIGINT` or `SIGQUIT`, unless it is subscribed to, was blocked or ignored at the start, or is for process 1. `SIGPIPE` isn't one. One that dumps core is covered if the process dies before it first tries to start a thread. Threads may go on for a while, and a call under way may get no reply. A process that is sent one may never die, and then only safety holds. The process counts as killed only if it dies of a signal that the world sent it as a fatal one. MIR has no kills, so it then looks like a program that is still running. An exit, panic or crash that wins the race counts as itself, unless `SIGKILL` comes while it dumps core. A dump, as after a panic too, may create or replace a file, which no trace shows. An executable can't switch these signals off unseen: ignoring or catching one is a crash, and a block shows in the trace.
- **The executable can't invent a lack of memory or threads.** The executable aborts only if MIR does, or where MIR asks for stack or tables. A remap may be refused for no reason. Otherwise it fails to get memory or a thread only if Linux refused a matching request or MIR asked for more than the address space holds, and it can't ask `mmap`, `mremap` or `clone` for more than MIR and the `RuntimeConfig` allow. MIR itself may abort for lack of heap though Linux has refused nothing.
- **A program gets its real arguments and environment.** They are three more statics, made from `inputs_of` the launch. The strings and the lists of their addresses are Linux's own, on the first stack.
- **`ulimit -s` sets `stack_size`.** The compiler's default applies only if the limit is above about 21 TiB, as when it is unlimited. `main` runs on Linux's own stack. Ours claims the limit, or the machine's memory and swap if that is less. Then its other threads get the default. Starting a thread may take the size that the spawn names, or `stack_size` if it names none, plus `thread_overhead`. That is the room that the compiler keeps for its runtime, which `codegen::runtime_config` states, and the room that MIR's layouts give the thread locals. Nothing promises that a thread gets that much.

## Reading order

These definitions are trusted, with [MIR's semantics](../../../logic/semantics/README.md) and [the claims](../../../logic/guarantees/README.md) that they cite. A crate's are in its `specs/`, and none is in `lemmas/`. A build's contract covers a claim in `Type 0`.

| Library | Read | Then skim |
|---|---|---|
| `behavior` | `Behavior`, `Budget`, `Locals` | |
| `linux` | `Executable`, `NewMemory`, `Rights`, `Settings`, `Claim` | `Observe`, `Subset`, `Vdso` |
| `x86` | | `Subset`, the instructions that an executable may run, and what AVX-512 needs of the host |
| `../../../logic/linux/inputs` | `Inputs` | |
| `../../../logic/linux/calls` | `Calls`, `Translation`, `Vectored`, `Messages`, `Attributes`, `SystemCalls` | `Proofs` |
| `../../../logic/linux/descriptors` | `Table` | |
| `../codegen` | `Program`, whose `IsBuiltFrom` is what a build ensures, and for a claim above `Type 0` the statement in `Lemmas/AnyClaim` | `Crate`, `Closed`, and the struct `Named` |
| `../../mir` | | `Items`, `Meaning`, `Constants`, `Bodies`, and `Internal`'s `Grammar`, `Parser` and `Nesting`. Their types are the crate's structs and enums, some by way of `Types` |
| `../link` | | `file_of` in `Loading` |
| `../../base` | | `Bytes` in `Text` |
| `../abi/tables/model` | | `Item` and `IsIn` in `Table` |
| `../codegen/baseline/refinement` | | `function_constants` and `in_constants` in `Internal/Uses` |
| `../../lemmas` | `IfOk` in `Results`, which wraps what each build ensures | `from_le_bytes` in `Digits`, `Width` and `bytes` in `Widths`, and `get_or_zero` in `Lists` |
| `../build/assembled` | With an `asm fn`, `IsBuiltWithRoutines` in `Assembled`, and likewise `Lemmas/AnyClaim` | |
| `../codegen/common/assembly` | With an `asm fn`, `IsAssembled` in `Assembly` | |

## What is assumed

- If the `RuntimeConfig` has `uses_avx512`, which only `--processor` sets, the processor has the parts of AVX-512 that `HasAvx512` lists, and Linux enables them. The executable neither tests for that nor records it. On another processor, even one that is x86-64-v4, it may die by `SIGILL`, as a panic does.
- The model of x86-64 and Linux is right, the processor is x86-64-v3, and Linux enables AVX. That takes the conditions in the model's `CLAIM.md`: on the chip, hypervisor, kernel, launch, resources and platform, on what the world may do, and for progress its premises of fairness, and that no step is held up: Linux starves no thread and leaves none hanging. Most of its conditions on programs are demanded instead: the file may have no writable code, and has to keep to a subset of instructions, but for calling the vDSO's `clock_gettime`.
- Outside the vDSO, no instruction needs a page for data that isn't promised to its thread (proved). Threads use new memory only after the call that maps it has returned (proved). We take these, with the subset and the allowed calls, to meet L20 in the model's `CLAIM.md`, by an argument that isn't checked. `waits_for_return` is silent on a buffered store, a wake's look-up, the kernel's probes, another thread's unmapping, and a second address of a frame.
- The kernel acts as Linux 6.18 intends, and no defect of it or of the chip shows. The model claims no release, and admits a few known or suspected bugs of its own, in rare cases such as a race of a call with a freeze or with older stores. It also misses some rare runs after an event that it counts as harmless or a reply that it allows. Its Lean twin is what is tested, and the two are taken to be equal.
- A new or moved mapping goes in free pages, and spares the gap below the first stack. `RunsAs` and `RunsWell` assume no more of Linux's search for room, since they hold for every `Allocator` that doesn't page on demand. `linux/specs/Lemmas/Placement.antt` gives the model's usual one, which `AnyWorld.antt` keeps to.
- The kernel is built with the calls that the runtime makes, and with those that the model says can't fail, such as `getresuid`. Another call may be missing, if failing is all that it does.
- If a freeze makes Linux start a call again, the call's inputs haven't changed since it first started, but for a time limit. That isn't proved.
- A thread may have a real-time or deadline policy, inherited or set from outside. A thread that never sleeps can then starve another, and only safety holds. The heap and std sometimes wait without sleeping, as when an allocation waits for another thread's free, so even a total program may hang. A thread with a deadline policy can start no thread, unless the policy resets on fork. Either policy's limits may send `SIGKILL`, which is covered, or `SIGXCPU`, which isn't once the program has tried to start a thread or if it was blocked at the start.
- No uprobe is set in the process, since the model then says nothing.
- The vDSO's `__vdso_clock_gettime`, if there is one, acts as the system call does, and uses at most 4088 bytes of its caller's stack. Its code isn't proved.
- If the program reads a clock, `RDTSC` isn't turned off, as by `PR_SET_TSC`. Otherwise ours may die by `SIGSEGV`.
- `execve` finishes. The file reserves room for its statics and tables, so `ulimit -d`, `ulimit -v` and the machine's memory and swap have to allow for them. Otherwise Linux kills it with `SIGSEGV`.
- No unsubscribed signal that kills by default, other than `SIGKILL`, is sent:
  - if a fault can raise it, as with `SIGSEGV`,
  - if it dumps core, as `SIGQUIT`, `SIGABRT`, `SIGXCPU` and `SIGXFSZ` do, and the program has tried to start a thread or tries to before it dies, even if the signal came during the call that subscribes to it,
  - once the program has blocked a signal after trying to start a thread,
  - during a freeze or other disturbance in `CLAIM.md`, or while its mark lasts,
  - to process 1 once it has trapped, or
  - if a `signalfd` of the process, even an inherited one, could read it though the program hasn't subscribed to it.

  std makes no such block, and makes such a `signalfd` only in its raw `os::linux::signalfd4`, and in `Signals::new` just before that subscribes. In each of these cases, `keeps` holds at every state before the signal is sent, but nothing covers the rest, in which threads may still make calls. In the model, one thread may start a call again while another takes the signal, which MIR's trace wouldn't show.
- The executable doesn't change and stays readable. Each of its pages can be brought in, which a hole on a full tmpfs can't. No other process changes the limit on its stack. A lack of memory doesn't make Linux fail in a way that the model lacks (L17 and L18 in `CLAIM.md`).
- Linux doesn't refuse to grow `main`'s stack where the executable touches it within its limit. Ours grows it only by a system call, and tries smaller sizes if that is refused, as under `ulimit -v`. The theorems cover that.
- Every timed wait expires, though Linux may treat one of centuries as endless.
- If Linux grows the first stack where the model doesn't, as it may for a profiler, the run doesn't depend on it.
- No open file is the process's own memory, as `/proc/self/mem` is. No proof checks this, any path can be a link to such a file, and without it even memory safety is lost: with `lseek` or `pwrite64`, a write to that file reaches any address.
- Descriptors 0, 1 and 2 are open at the start. Otherwise a file that the program opens can take one of those numbers, and a print can land in it. The theorems about calls hold either way.
- The model assumes more of files, with the same risk. The process isn't sent and doesn't hold, open or try to open a special file, such as most devices or a file in `/sys/kernel/debug`, and it changes nothing in `/proc` or `/sys`, even through another file or by opening or reading a file. It doesn't write to or otherwise change a raw disk, such as `/dev/sda`, that is mounted or otherwise in use, or a file that backs a device, swap, mount or layer in use. Nor does it set up, change or remove devices through a socket. U1 and U2 in `CLAIM.md` list the files. No file server, such as a FUSE or network one, answers outside what the model allows, and no other event of U9 happens. Other processes may change any ordinary file but the executable, or one that backs a device, swap, mount or layer in use.
- A system call may raise `SIGPIPE`, which the executable has to ignore and which isn't blocked at the start. It raises no other, not even a fatal one, so a `SIGXFSZ` from the program's own write isn't covered. If the program blocks a signal before it first tries to start a thread, that signal may arrive once the call has returned, and wait for a `signalfd` to read it. One that it could block may arrive at any time if it is blocked at the start. No other signal but a fatal one arrives or is pending, even one that's blocked, that only stops the process, or that comes from a timer, a terminal, a child, an inherited descriptor or a limit on CPU time or file size. One that Linux drops at once doesn't count, such as a hang-up's `SIGCONT` unless that is blocked.
- No seccomp filter refuses `restart_syscall`, or a usual use of a call that this program needs. `NeedsCall` says which: `sysinfo`, `getrlimit`, an `rt_sigprocmask` that only reads an address, `rt_sigaction`, `exit_group`, and those for each operation that some run of its MIR gets to with these inputs. For a call with commands, such as `ioctl`, that means only those commands. A filter may ban all others, so the executable can't make them. It may compare the whole registers that a call uses, since the upper half of a `u32`'s is zero.

A program can break these by its own calls, and no proof sees that:
