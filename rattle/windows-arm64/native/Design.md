# Native Windows ARM64: the library and the back end, in Rattle

Status: approved on 2026-12-26. Steps 1 and 2 of the [order of work](#order-of-work),
the library, are done. The back end isn't built yet.

## Intent

When this was written, [BuildNative.ps1](../BuildNative.ps1) turned the compiler's MIR into a
Windows program with [mir-native](main.rs), 4,200 lines of Rust that write LLVM
IR, and clang. The program then believed that it ran on Linux:
`linux.c` translated the library's Linux calls for Windows.

This replaces all three with Rattle. The library calls Windows itself, and a
Rattle program writes the machine code and the `.exe`. `linux.c` is deleted, and
`mir-native` will be.

## Goals

- **A Windows library.** Programs are built for `aarch64-windows`. They call
  Windows's DLLs directly, and see Windows's paths and error numbers.
- **`rattle-arm64`**, written in Rattle, reads the MIR files of a whole program
  and writes an ARM64 `.exe`. No clang, linker, C runtime or C file takes part.
- **`SelfBuild.ps1` passes that way:** the compiler and the back end build
  themselves twice, with the same MIR and executables.
- **A chain from sources:** Stage 0 builds the first back end too, so nothing
  depends on `mir-native` or on a binary that someone kept.

## Not goals

- **Stage 0 keeps its tools:** clang, `runtime.c` and the Rust tool `mir-llvm`.
  Only the first generation uses them.
- **Proofs.** The library's contracts about files and I/O describe Linux's
  calls, and the quick generator's describe x86-64. Neither covers what replaces
  them, and `rattle-build` doesn't check contracts.
- What `linux.c` lacked: sockets, signals, pipes and owners of files.
- What the quick generator declines and neither the compiler nor its library
  uses. See [What it compiles](#what-it-compiles).
- The optimizing generator, debug information, unwind tables, and the full
  command in `compiler/cli/rattle`.

## What would make it a failure

- Code that is silently wrong. What can't be compiled, or has no Windows version,
  stops the build with its name and the reason, if the program can reach it.
- Changes to upstream's folders for the sake of this port.
- A Linux layer under another name: a table of descriptors, Linux's error
  numbers, or translated calls.

## Approaches

**The back end**

| | Approach | Trade-off |
|---|---|---|
| A | One pass, every value in memory | Smallest. The compiler would take about 36 s for itself, where LLVM's takes 4.4 s |
| B | The same with register allocation | Faster code, harder to debug |
| **C** | **Port the quick generator** | **Best code and closest to upstream. The most code to understand, and the most for Stage 0 to build** |

C was picked. A measurement showed that it needs no second generator beside it:
upstream's specializer and quick generator, built for Windows and run on the
MIR of the compiler's 42 crates, compiled 40,372 of 40,494 functions in 3 s on
one thread, and no generic function stayed shared. Of the other 122, 113
compiled when read from MIR. Eight, all in `std`, make a Linux call with more
than six operands. One, in `core`, has a variable over 1 MiB.

**The operating system**

| | Approach | Trade-off |
|---|---|---|
| 1 | Rewrite `linux.c` in Rattle | About 1,000 lines and an unchanged library, but programs still see Linux |
| **2** | **A Windows version of the library** | **Really native. 28 library files call Linux, and each needs a Windows version or a build error** |

2 was picked, with the `.exe` written directly. Calling `ntdll`'s system calls
by number was left out: Windows changes the numbers between versions.

## Part 1: the library

**How a call is made.** `#[system_call = "kernel32!CreateFileW"]` declares a
function of a DLL. The front end takes any name there and puts it in the MIR.
That was tried with today's compiler. It takes such declarations only in `core`,
`alloc`, `os` and `std`, so they all go in `os`. The back end makes an import
of a name with a `!`. It refuses one without, which is Linux's. So a library
file that nobody has ported stops only the builds that reach it.

**How it is put together.** A build step copies `library/os` and `library/std`
to the build folder and lays the files of `native/library` over them. An edit to
an upstream file is a checked replacement that fails if the text isn't there
exactly once (`Update-CompilerText`). Upstream's files stay as they are.

| New in `os` | What it has |
|---|---|
| `windows/calls.rt` | The declarations, and nothing else |
| `windows/error.rt` | `GetLastError` as a `Result` |
| `windows/text.rt` | UTF-8 to UTF-16 and back |
| `windows/runtime.rt` | Start, stops, faults, pages, threads, waiting |

In `std`, these areas get Windows versions: files, folders, metadata, locks on
files, the console, arguments and environment, clocks, sleep, random bytes, the
number of processors, paths, and the kinds and messages of errors.

### Decisions

- **Handles.** A `File` keeps its Windows handle in the 32 bits that it has for
  Linux's descriptor. Windows promises that handles fit. There is no table.
- **Results.** A 32-bit result leaves the upper half of the register undefined.
  `calls.rt` is the only place that sees the raw word, so each function there
  narrows it.
- **Errors.** `raw_os_error` gives Windows's number, such as 2 or 5. `ErrorKind`
  and the messages come from a table of those.
- **Paths.** Both `\` and `/` separate, `\` is written, and drives and
  `\\server\share` are prefixes, as in Rust on Windows. A path passes through
  `GetFullPathNameW` and gets `\\?\` if it is long. Text stays UTF-8 in Rattle.
  A name that isn't valid UTF-16 is an error, not a changed name.
- **Unix's own API,** such as file modes and user numbers, isn't there. Using it
  is a build error.
- **Stops** keep today's messages and exit codes: a panic, a full stack, no
  memory, and a fault with its address.
- **Threads** come from `CreateThread`, waiting from `WaitOnAddress`. The main
  code runs on a thread with 1 GiB of reserved stack, as now.
- **Target.** The compiler that this makes builds for `aarch64-windows`, so
  `cfg(windows)` holds. A crate that names Linux, or no target, counts as supporting
  Windows too, since the library names none and the compiler's crates name only
  Linux. What a program really uses of Linux is an error when its code is made.
  Both are checked edits in a copy of `driver` and `resolve`.

## Part 2: the back end

```
MIR files ── specializer ── reader, passes ── allocate, emit, encode ── .exe
             upstream's     quick's own       new, for ARM64            new
```

**Used as they are:** the crates `mir`, `layout` and `specializer`, and the parts
of `quick` that read, fold, promote, thread and sweep. They work on a small
instruction set of words ([flat_ir](../../compiler/backend/codegen/quick/ir/src/lib.rt)),
which has little of x86 in it.

**Replaced:** about 7,500 lines, contracts included: `allocate`, `emit` and
`encode`.

**Edited in the copy:** the registers and aborts in `calls`, how `lookups` finds
a table, and calls of the system: up to eight operands in place of six, and the
DLL's name kept. `CreateFileW` has seven, and no call that we need has more
than eight.

The copy is made as in part 1.

### What it compiles

Everything in the compiler and its library, and any other program that the
quick generator takes. That is less than `mir-native` takes. A program doesn't
build if it reaches one of these:

- opening a `dyn` that hides a type, as upcasting does (`with_witness`);
- an operation on lanes that quick's README lists as declined, or one of the
  rarer operations on 128 bits;
- a function that resumes, unless the specializer makes it a plain one.

None of the compiler's 42 crates opens a `dyn`. These can be added later, one
at a time.

### Decisions

- **Registers.** Arguments go in `x0`–`x7` and `v0`–`v7`, and results in the
  first registers of each kind. `x9`–`x15` are free to use, `x19`–`x28` are
  kept by calls, `x16` and `x17` are for the emitter, and `x29`, `x30` and `sp`
  have their usual roles. `x18` is Windows's: it is read to find thread locals,
  and never written. `v8`–`v15` are never used, since Windows expects them kept.
- **Windows's convention is then ours,** for numbers and pointers. So a call to a
  DLL is an ordinary call through the import table, and Windows can call a
  Rattle function of that kind directly, as it does to start a thread or report a
  fault.
- **x86's meanings.** The instruction set borrows some from x86: condition
  numbers, float comparisons that give parity, shift counts, what a count of
  zeros gives for zero, what an out of range float gives as an integer, and
  division of two words by one. Each gets the ARM64 code that gives the result
  that the specification of the operation asks for (`quick/ir/specs`), and a
  test at its edges.
- **Memory order.** ARM64 orders less than x86-64. Every `Atomic` becomes an
  acquiring, releasing instruction: `ldar`, `stlr`, `swpal`, `casal`, `ldaddal`
  and the like. A plain load or store stays plain. The library makes a
  sequentially consistent fence from a swap, and a store of that order is one
  too, so `swpal` has to order what is around it like a full barrier. ARM's
  model says so of these instructions, but not of a loop of `ldaxr` and
  `stlxr`, so those loops aren't used. A `Barrier` has no code, as on x86-64.
  It only keeps the passes from moving memory accesses.
- **`dyn` and function pointers.** Upstream builds tables at run time, with a
  runtime in x86-64 assembly. Here the whole program is known, so tables and
  descriptors are constants in the file. A request that isn't closed stops the
  build.
- **Thunks.** A call through a descriptor passes each scalar as a word and all
  else by address, whatever the callee's own convention is. So a function that
  a table or pointer names, and whose convention differs, gets a small piece of
  code between the two, as upstream's do. This keeps `calls` as it is.
- **The runtime is Rattle code.** What quick calls `Runtime`, such as pages,
  threads, waiting and stops, becomes a call to a function of
  `os::windows::runtime`, found by its path.
- **Aborts.** Quick reports every abort but a panic as one kind. Ours keeps the
  kinds apart, so that the message still says what ran out.
- **Stack.** A frame over 4 KiB touches each page as it is made, so that overflow
  meets Windows's guard page.
- **Vectors.** Lanes of 16 bytes use NEON. What NEON has no instruction for,
  such as a mask of the lanes' top bits, takes a few.
- **The file** has code, constants, data, imports, the thread locals' template
  and base relocations, since Windows on ARM64 always moves a program. It has
  no time stamp.
- **What is reached.** The program starts at `main` and the runtime's entry, and
  follows calls, statics and tables. Nothing else is compiled.
- **Order.** Functions are written in the order in which they are found, on one
  thread, so equal input gives equal bytes. Threads can come later.

### Files

| Path in `windows-arm64/native` | What it has |
|---|---|
| `library/os`, `library/std` | The Windows files laid over the library |
| `backend/allocate`, `emit`, `encode` | The ARM64 replacements |
| `backend/program.rt` | What the program reaches, statics, tables, thread locals |
| `backend/thunks.rt` | The code behind descriptors |
| `backend/image.rt` | The `.exe` |
| `rattle-arm64.rt` | The command: `rattle-arm64 CRATE OUTPUT FILE..` |

## Tests

1. **The library.** A program for each area, with its edges: long paths, names
   outside ASCII, missing files, folders in use, closed output, offsets over
   4 GiB. This has what `linux-test.c` checked before it was deleted.
2. **Encoder.** Each form of instruction, with its extreme operands, against
   what clang's assembler makes of the same text. This needs clang, and the
   build doesn't.
3. **Operations.** Small programs for each operation of the instruction set and
   its edges, for all widths. Built by both `mir-native` and the new back end,
   the output has to be equal. `mir-native` can be wrong too, so a difference is
   settled by the MIR's definition. The agreed output is kept beside each
   program, so the test still works when `mir-native` is gone.
4. **Generated programs.** Upstream's generator of random programs
   (`codegen/baseline/tests/programs`), run in the compiler's interpreter and as
   ARM64 code.
5. **Threads.** Atomic counters, a mutex and message passing under load. These
   can only show an error, not rule one out.
6. **The compiler.** `rattle-build`, built by the new back end, has to write the
   same MIR for all 42 crates as the one that LLVM made from the same sources.
   This runs once, before `mir-native` goes. After that, the fixed point of
   test 7 stands in for it.
7. **`TestNative.ps1` and `SelfBuild.ps1`,** without `mir-native` or clang.
8. **The imports** of the finished compiler name only Windows's own DLLs.

## Order of work

Each part is first tested with a known one on the other side.

1. **The library, built by `mir-native`.** Done. It learns to call `DLL!name` and the
   Rattle runtime. First what the compiler needs: files, console, arguments,
   memory and threads. It made only five of the 51 Linux calls in the last
   self-build: open, read, write, close and status. `SelfBuild.ps1` passes.
2. **The rest that `linux.c` had.** Done. Test 1 passes, and `linux.c` is deleted. A
   call that Windows doesn't have stops the build.
3. **First program from the back end.** Encoder, allocation and emission for
   integers, memory, calls and branches, statics and the `.exe`. `hello` runs.
4. **All of it.** Floats, vectors, 128 bits, atomics, tables, thunks, and the
   large variable that quick declines. Tests 2 to 5 pass.
5. **Self-build.** Tests 6 to 8 pass, with `mir-native` making only the first
   back end. The compile time and code size are reported beside LLVM's.
6. **From sources.** Stage 0 builds the first back end. Then `mir-native` is
   deleted, `BuildNative.ps1` calls neither `rustc` nor clang, and the documents
   change.

Until step 6, each build takes seconds, since today's compiler and `mir-native`
make it.

## Risks

- **Step 6 is the slow one.** Stage 0 has to translate about 45,000 more lines,
  contracts not counted, which is more than the resolver, its largest crate so
  far. It takes hours for each full try, most of the machine's memory, and
  probably more edits where Stage 0 lacks a method. If it can't be done,
  `mir-native` stays as the seed of the first back end, and only that.
- **Hidden x86 assumptions** in the part that is used as it is. Tests 3, 4 and 6
  are there to find them.
- **Upstream's library changes.** Each file that we replace whole can fall
  behind. The build compares upstream's version with the hash of the one that
  ours was made from, and stops if it differs.
- **Speed is not promised.** The code has registers and inlining, so it should
  be well ahead of the 36 s without optimization, but nothing has been measured.

## Left to the builder

How the allocator weighs its larger set of registers, the choice of
instructions, the layout of the file's sections, which library files are edited
and which are replaced whole, and how the tests are split into files.
