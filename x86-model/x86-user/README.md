# User programs on the x86 model

A small-step semantics for a process under Linux 6.18, in Lean (`lean/`) and antt (`antt/`, the same files and names except as `antt/README.md` lists).

A process is a set of threads that run the instruction trees of `../x86` on its memory system. Two things are replaced: an address space answers translations, and a specification of the kernel takes over at a system call, fault, interrupt or signal. `Machine/Step` lists every step, for any kernel. It is not the `Step` of `../x86`: no theorem here relates the two, and those of `../x86` about runs do not cover processes.

An operating system supplies an `Interface` and a `Kernel` for it. It must still set up processors as Linux does (`UserConfig`, `ThreadMode`), be entered by SYSCALL with null data segments, number its processes, and make do with the requests of `KernelReq`, whose `fork` and `exec` follow Unix.

`Linux.kernel A scope` is the kernel for an allocator `A` and the processes in `scope` (`linux` takes `Allocator.any` and `Scope.alone`), and `Loaded` is the state in which a program starts.

This is an interface. Programs are proved against it, and an operating system has to be shown separately to match it. Nothing here proves that of any system.

Build with `lake build` in `lean/` and, under `../env.sh`, `antt check X86User` in `antt/`; `Proofs/Proved` checks that each statement has a proof and, in Lean, the axioms, as in `../x86`. The Lean package is `x86-user`, imported as `X86User`. `../x86-run` runs binaries on these definitions, such as the three in `examples/`.

`examples/Steps.lean` shows how to run a file in Lean. Its header has the command. Its launch is valid, but Linux gives none like it, since `auxv` is empty.

## Reading order

Paths are under `lean/X86User/`.

| Files | Contents |
|---|---|
| Machine/: AddressSpace, UserConfig, Entry | What is mapped; how processors are set up for user code; what entering and leaving the kernel does to registers |
| Machine/: Interface, KernelProg, KernelOps, Kernel | The types that an operating system supplies, and events; kernel code as a tree of requests; single requests; the kernel as a parameter |
| Machine/: UserMachine, Pins, Step | The state of all threads; buffers that the kernel holds during a call, and races on them; every step |
| Machine/: World, Closed | The outside; a machine in a world, with its trace |
| Machine/: Modelled, Properties | The states the model covers; fairness; Defined, Partial and Total, from any state |
| Abi, Linux/: Interface, Attr, State, Choose, Monad | The numbers and flags of Linux; what it exchanges with the outside and chooses; users and groups; what it keeps; the monad it is written in, and how a call fails |
| Linux/: Kernel, Syscalls, Return | Entering the kernel, faults included; the list of system calls; finishing a call, taking signals and going back to user code |
| Linux/: Fork, Exit, WorldActions | Starting and ending threads and processes; what acts of the world do |
| Linux/External/: Signature, Checks, Rows, Replies, Marshal, FdPromises, OpenFiles, SignalRecords; Linux/Descriptors | What a row says of a call about the outside world; tests that rows share; the table of rows; how results and output hang together; how a row becomes a request and a reply; what a descriptor promises; what `dup` shares; what a `signalfd` gives; which descriptors are open |
| Linux/Mm/: PageRange, Pages, UserCopy, Stack, Placement, Allocator, Touch | Ranges of pages; changes to the space; buffers that may fault; the main thread's stack; where Linux finds room; where memory goes and when it is refused, as a parameter; first use of a page |
| The other files that Linux/Kernel needs | The remaining calls, filters, signals, faults, mapped files and the vDSO, in any order |
| Abi/Elf, Linux/Execve/ | What `execve` produces |
| Linux/: Settings, Host; Correct | The machine that runs Linux, and the hosts the claim covers; what it means for a file to be correct |
| EqUpToRest, Theorems | The theorems: valid hosts, loads, fair runs and answers exist, the interpreter is exact, and a subset suffices |
| Exec, Proofs | An interpreter, a loader and a valid host, and the proofs; not part of the definition |

A new system call needs its name and number in `Abi/Sysno`, and a row in `Linux/External/Rows` or a case in `Linux/Syscalls` or `dispatch`. Nothing checks that the calls it affects were changed. `../x86-run` lists some calls again in `X86Run/Run/Host/Outside`, and runs a newly added call on the host unless `refusedCalls` or `confine.c` refuses it.

## The world and the allocator

A process is an open system whose steps show events. The world, an I/O automaton, closes it. It hears requests and notices, replies, answers RDTSC and RDRAND, and takes steps of its own, which may act on the process: send, look at, take or steer signals, set or expire a timer, interrupt or fault a thread, order futex wakes, grow its stack, let threads end late, take descriptors or change their limit unseen, look at its mappings, or read, write or resize a mapped file.

The world says which requests it describes (`describes`), among them news that the data of a call has `changed`. It stops when the last process in the model ends, which is the moment before Linux lets go of its mappings and descriptors. The model may end the process with calls unanswered, even if their replies are due.

A world covers only runs with the acts, replies and values that it can give, so a proof says nothing of code for an error, short count or signal that the world never gives. In a fair run no thread waits for ever for a reply that the world promises (`willReply`). `../x86-demo/X86Demo/Output.lean` defines a world.

