# Can Rattle build itself on Windows ARM64?

**Yes, without its proofs and its own back end.** Stage 0 builds this
repository's compiler driver as a native Windows program. That program
compiles the standard library and the compiler, and the result compiles them
again to the same bytes. [mir-native](native/main.rs), written in Rust, and
clang still turn MIR into machine code, and no contract is checked.
See [The compiler builds itself](#the-compiler-builds-itself).

A separate pair of Rattle programs compiles small sources into Windows ARM64
executables with a back end that is written in Rattle too.

## The compiler builds itself

From `rattle/windows-arm64`, with LLVM MinGW, `rustc` and an AnTT that has
multi-query support, run

```powershell
$first = ./stage0/TestCompilerCrate.ps1 driver -StageCache ./build/compiler-cache `
    -ModuleCache ./build/checker-cache -BatchesPerCheck 8 -Checker $antt
$last = ./SelfBuild.ps1 -Compiler $first.Executable
./TestNative.ps1 -Compiler $last.Executable
./TestLibrary.ps1 -Compiler $last.Executable
./BuildNative.ps1 native/tests/words.rt -Compiler $last.Executable -Directory ./build/words
```

| Generation | Compiled by | Time |
|---|---|---|
| 1 | Stage 0, the reference front end in AnTT | hours from nothing, about 15 minutes if only the program changed |
| 2 | generation 1 | 45 s |
| 3 | generation 2 | 18 s |

[SelfBuild.ps1](SelfBuild.ps1) makes generations 2 and 3. It requires the
same MIR for each of the 42 crates and the same executable, byte for byte.

[rattle-build.rt](stage0/bootstrap/rattle-build.rt) is the program in all
three. It runs the compiler's [driver](../compiler/driver/src/lib.rt) on the
crates of a manifest and writes the MIR of each. [BuildNative.ps1](BuildNative.ps1)
makes the manifest from the `BUILD.bazel` files, and then an executable:
`mir-native` reads the MIR of the whole program, instantiates what `main`
reaches and writes LLVM IR, which clang compiles.

- Generations 2 and 3 build for `aarch64-windows`, and generation 1 for
  `x86_64-linux`. [Compiler.ps1](native/Compiler.ps1) makes that change in a
  copy of `driver` and `resolve`.
- [Library.ps1](native/Library.ps1) copies upstream's `library/os` and
  `library/std` and lays the files in [native/library](native/library) over
  them. Those call Windows's DLLs directly. Paths, threads, files, folders,
  clocks and arguments work. A program that uses sockets, signals or pipes
  doesn't build, and the error names the calls. Until 26 December 2026 a C
  file, `linux.c`, translated the library's Linux calls instead.
- [TestLibrary.ps1](TestLibrary.ps1) tests that library.
- From generation 2 on, the other crates below the program are compiled from
  `library` and `compiler` in this repository. In `compiler`, the port taught
  `syntax/expand`, `resolve` and `driver` the target `aarch64-windows`.
- One crate is replaced. A
  [stand-in](stage0/bootstrap/codegen/lib.rt) for `compiler/backend/codegen`
  leaves out the x86-64 back end, so the driver can't write objects.
- Generation 1 has small edits where Stage 0 lacks a method or a rule.
  `Update-Driver` and `Update-Interpreter` in
  [BootstrapSources.ps1](stage0/BootstrapSources.ps1) list them, and
  [TestShims.ps1](stage0/TestShims.ps1) compares what stands in for the
  library with Rust's.
- `rattle-build` checks types and borrows. It doesn't check contracts or
  proofs, so this says nothing about the compiler's correctness.

Two steps of generation 1 need more memory in one process than a machine
with 16 GB has. [AdvanceInParts.ps1](stage0/AdvanceInParts.ps1) and
[AssembleInParts.ps1](stage0/AssembleInParts.ps1) do them in smaller ones
that fit, and give the same text. `mir-llvm` also splits
the program, since clang takes 29 GB for one module of its size at `-O1`.
Run nothing else that is large meanwhile.

## Native source compiler

From `rattle/windows-arm64` in a kit built with `-WithCompiler`, run

```powershell
./CompileArm64.ps1 examples/stage0.rt -Compiler ./tools/rattle-compile.exe -Run
./stage0/TestNativeCompiler.ps1
```

The [source compiler](stage0/bootstrap/rattle-compile.rt) reads a single
trusted UTF-8 file targeting `aarch64-windows`. It uses the upstream
parser, resolver, trait solver, body type checker, elaborator, borrow
checker and lowerer. It calls `known::admit_unproved` and writes packed
MIR (`.rmi`). The Rattle backend selects instructions, writes an object
(`.rto`) and links a Windows executable. The PowerShell driver runs
the image in the AnTT model before publishing the three artifacts.
`-Run` also executes it on Windows and compares the exit codes.

This tests concrete executions. It does not prove contracts, verify
the compiler, or establish that arbitrary MIR is safe. Use ordinary
functions over bytes and booleans with a parameterless `main` returning
`u8`. There is no library loading, macro expansion, general generic
instantiation, external linking or Windows API access on this path.

For a checkout, build the tools with Stage 0 and LLVM MinGW. The 27
libraries share a trusted local stage cache. Use an AnTT build with
multi-query support for `-BatchesPerCheck 8`. A cold build can take
hours. Run one build at a time.

```powershell
$cache = './build/compiler-cache'
$backend = ./stage0/BuildArm64Backend.ps1 -StageCache $cache
$compiler = ./stage0/TestCompilerCrate.ps1 compile -StageCache $cache `
    -ModuleCache ./build/checker-cache -BatchesPerCheck 8
$tools = @{ Compiler = $compiler.Executable; Emitter = $backend.Executable }
./stage0/TestNativeCompiler.ps1 @tools
./CompileArm64.ps1 examples/stage0.rt @tools -Run
```

The compiler build defaults to a 48-million-node arena, 32 MiB stack
reserve and `-Optimization 0`. The unoptimized executable exceeds the
128 MiB reach of an ARM64 direct call. Per-function sections allow the
linker to insert branch thunks. Use `-Optimization 2` for packaging.
The portable run needs PowerShell and the bundled tools only.

The test checks nine programs including recursion, eight register
parameters, a forward call, two loop forms and a Boolean return.
It also checks eight failures spanning syntax, name resolution, target,
entry point, type and borrow checking, unsupported instructions and a
modeled arithmetic fault. Rejected programs must preserve earlier files.

## Native ARM64 object and link steps

```powershell
Set-Location rattle/windows-arm64
$backend = ./stage0/BuildArm64Backend.ps1 -StageCache ./build/compiler-cache
$program = ./CompileArm64.ps1 examples/stage0.rt -Emitter $backend.Executable -Run
$program | Format-List
./stage0/TestArm64Backend.ps1 -StageCache ./build/compiler-cache
```

[BuildArm64Backend.ps1](stage0/BuildArm64Backend.ps1) retargets the
[bootstrap main](../compiler/cli/bootstrap/src/main.rt). It keeps the
argument and pool setup, replaces early output deletion with option
validation and publishes files through the Windows writer. The entry
point calls the [Windows CLI](stage0/bootstrap/arm64/lib.rt).

Without `-Compiler` the reference front end selects instructions in AnTT. The native
`object --baseline` step consumes its `selection.txt` and writes a single
`.rto` with a closed program and a constant for its unwind table. The
declaration names the crate and marks the Direct ARM64 format. The
`link --unproved` step checks the declarations, the absence of imports
and relocations and the packed frame records. It creates a PE32+ console
image. These steps support one input. They cannot link arbitrary upstream
objects or take upstream bodies as input.

The driver runs the executable model before it publishes the final file.
The CLI alone does no model check. Only use trusted inputs. The test
compares code and unwind records with the Clang path and checks failure
handling on malformed selections and objects.

## Packed MIR input

```powershell
$cache = './build/compiler-cache'
$backend = ./stage0/BuildArm64Backend.ps1 -StageCache $cache
$packed = ./stage0/TestPackedMir.ps1 -StageCache $cache -Emitter $backend.Executable
./CompileArm64.ps1 $packed.Mir -Emitter $backend.Executable -Run
```

The [Rattle selector](stage0/bootstrap/arm64/packed.rt) also reads
`.rmi` directly in the `object --baseline` step. A file is
`encoding::to_bytes` of a version (`0x524d4901u64`), entry ID and
closed set of functions, with type
`(u64, (ItemId, IdVec<(), (ItemId, PackedFunction)>))`.
This experimental Windows format uses upstream
[packed functions](../compiler/mir/src/packed.rt).
It is distinct from an upstream compiler bodies file. The
[example writer](stage0/bootstrap/packed_examples.rt) constructs MIR
with the compiler's `BodyBuf` API. It does not lower Rattle source.

Only use trusted, well-typed MIR. The decoder checks the checksum,
version and shape. The selector checks the Direct subset and walks
nested statements using an explicit stack. Storage addresses stay
within their scopes. Calls retain the entire 64-bit item ID. The
emitter requires a matching definition and arity for each call. There
is no borrow check or proof of MIR safety. The driver models the final
PE before publication, just as it does for source input.

The packed example runs a loop with a stack slot, a call and a block
exit. The test compares the object byte for byte with the one produced
from an independently written instruction list. It also checks missing
callees, division, an expired slot, a different format version, damaged
bytes, truncated input and two attempted uses of wide scratch slots.
Each rejected build must preserve an existing output file.
The [lowerer](../compiler/lower/src/emitter.rt) appends scratch locals
to every function. The selector preserves the numbering of `usize` and
`u32` slots but refuses to use them as byte operands or destinations.

## Reproduce the readiness check

From the repository root in PowerShell 7.4 or newer, run either command.

```powershell
./rattle/windows-arm64/stage0/BootstrapReadiness.ps1 -InventoryOnly
./rattle/windows-arm64/stage0/BootstrapReadiness.ps1
```

The inventory needs only the checkout. The full run executes trusted test
programs on Windows ARM64. It uses [Stage0.ps1](Stage0.ps1) with the
[LLVM backend](README.md#llvm-backend-for-reference-mir), the Windows
runtime and a release AnTT checker. The checker limit is 4 GiB per
evaluation for most probes, 6 GiB for `stack`, `walk`, `pool_single`,
`parallel`, `object` and `encoding`, and 8 GiB for `mir`.
Use `-Checker` for another checker path. Use `-Probe file_header` or
`-Probe 'derive-*'` to rerun selected cases.

Look under `rattle/windows-arm64/build/bootstrap` or set `-Directory`.
The script writes `inventory.json` and prints a fresh run directory for
`probes.json`, copied inputs and compiler output. Each probe records the
labels whose target declaration changed. Upstream sources stay untouched.

| Status | Meaning |
| --- | --- |
| Native | The linked executable returned 42 on Windows ARM64. |
| MIR | The reference front end accepted the input. Emission and execution were skipped. |
| Rejected | The reference front end returned an invalid-source diagnostic. |
| Error | A tool failed, the checker was inconclusive or a native control failed. The script fails. |

A successful report can contain rejections. These probes measure support
and do not establish an ARM64 verification theorem.

## Dependency inventory

Measured on `1b23f5a1c` before generating bootstrap sources. Each row
includes its entry point and all transitive dependencies in build order.
The two graphs overlap. File counts cover the `.rt` trees on disk.

| [Upstream stage](../bootstrap/README.md) | Crates | Files | Explicit Linux-only roots | Missing roots |
| --- | ---: | ---: | ---: | ---: |
| 1 · [bootstrap](../compiler/cli/bootstrap/src/main.rt) | 76 | 2,172 | 54 | 2 |
| 2 · [rattle](../compiler/cli/rattle/src/main.rt) | 209 | 4,248 | 132 | 3 |

The inventory follows the same line-based dependency rules as
[steps.sh](../bootstrap/steps.sh), including implicit `library/core`.
Both ordered lists, crate names and direct dependencies matched the Bash
functions on this revision. An absent target declaration does not establish
Windows compatibility. Both stages need generated `table_listings` and
`compiler_source`. Stage 2 also needs `logic_hashes`. Upstream
`generate_sources` produces these under `rattle/build`.

### Generate the bootstrap crates on Windows

From a full checkout, run these in PowerShell. The first command includes
source generation, so you can also use it before the inventory.

```powershell
./rattle/windows-arm64/stage0/TestFiles.ps1 -CompilerSource
./rattle/windows-arm64/stage0/BootstrapReadiness.ps1 -InventoryOnly
```

[New-BootstrapSources.ps1](stage0/New-BootstrapSources.ps1) runs AnTT on
the upstream table printer and checks the x86 model bodies against
`model.lock` before assembling the logic manifest. It reproduces the Linux
hash input format, including LF endings for generated files, ordinal path
ordering and the two spaces after each digest. The generated files stay
under the ignored `rattle/build/compiler` directory. They describe the
upstream compiler, including its x86 target and Linux call table.

The native file test compiles the generated `compiler_source` crate with
the CLI's `SOURCE_HASH` alias and checks the version bytes in files written
by the ARM64 executable. The version block after the header is synthetic.
[TestHeaders.ps1](stage0/TestHeaders.ps1) uses the complete CLI
[header reader and writer](../compiler/cli/src/header.rt) with the
generated source hash. It extracts the version lists and their codec
from [link_versions](../compiler/backend/link/versions/src/lib.rt).
Interface recording still requires the resolver and code generator.

```powershell
./rattle/windows-arm64/stage0/TestHeaders.ps1 -StageCache ./rattle/windows-arm64/build/compiler-cache
```

The test writes two dependency checksums and a payload, then checks
both checksums and the rest of the file. It requires separate diagnostics
for a stale compiler, a wrong file kind and damaged or truncated data.
Like source generation, this test requires the full checkout.

After generation both inventories have zero missing roots. The bootstrap
has 2,174 files with 55 Linux-only roots and the full compiler has 4,251
files with 133 Linux-only roots.

## What reached the compiler

The entry probes submit each CLI source tree alone. Both returned
`crate excludes selected target`. Copies with only the root target changed
to `aarch64-windows` returned `an import names nothing that is visible`.
These runs omit the compiler dependencies, including `cli` and `pool`.
The diagnostic does not identify a particular missing import.

The library probes include their compiler dependencies in build order
and use Windows Stage 0 [core](stage0/core.rt) and [std](stage0/std/lib.rt).
By default the driver exposes all earlier libraries to each later one.
Use `-Staged` to pass the direct dependencies from the inventory. The `base`,
`walk`, `encoding`, `parallel`, `object` and `mir` probes always use stages
to stay within the checker budget. The 26
native controls run generated code. The other probes request MIR only.

| Input | Change in the probe | Result |
| --- | --- | --- |
| [step.rt](../compiler/base/stack/src/step.rt) | Unchanged module in a harness matching `Step::Call(40, 2)` | Native exit 42 |
| [wide_limits](../compiler/limits/optimizing/src/lib.rt) | Windows target, harness doubles `REGISTER_BITS` | Native exit 42 |
| [os](../library/os/src/lib.rt) | Unchanged library | Unresolved import |
| [limits](../compiler/limits/src/lib.rt) | Windows target, compiler configuration and diagnostics | Native exit 42 |
| [machine](../compiler/backend/x86/machine/src/lib.rt) | Windows target, register and width data types | Native exit 42 |
| [base_span](../compiler/base/src/span.rt) | Source span module, equality and debug formatting | Native exit 42 |
| [base_values](stage0/bootstrap/base.rt) | Typed tables, checked counts, small vectors, boxes, snapshots, names and bucket lookups | Native exit 42 |
| [base_reports](stage0/bootstrap/reports.rt) | Diagnostics with owned messages and source spans | Native exit 42 |
| [base_source](../compiler/base/src/source.rt) | UTF-8 snippets, lines and columns | Native exit 42 |
| [base_index](stage0/bootstrap/index.rt) | Index collisions, removal, resizing and repeated IDs | Native exit 42 |
| [base_filter](stage0/bootstrap/filter.rt) | Record IDs and check both bits through shared filters | Native exit 42 |
| [base_item](../compiler/base/src/item.rt) | Build a path and compare its ID with the ID computed from its components | Native exit 42 |
| [base](../compiler/base/src/lib.rt) | Windows target, complete crate with item paths and claims | Native exit 42 |
| [encoding](../compiler/encoding/src/lib.rt) | Windows target, complete crate with file codec, catalog and text compression | Native exit 42 |
| [stack](../compiler/base/stack/src/lib.rt) | Windows target, shared frames and a 100,000-step state machine | Native exit 42 |
| [walk](../compiler/base/walk/src/lib.rt) | Windows target, membership and traversal of 1,024 leaves | Native exit 42 |
| [mir](../compiler/mir/src/lib.rt) | Windows target, packed function, deferred validation, traversal and type hashing | Native exit 42 |
| [pool_single](stage0/bootstrap/pool/lib.rt) | Calling-thread pool with upstream agenda and ordered map | Native exit 42 |
| [parallel](../compiler/pool/parallel/src/lib.rt) | Shards, reachability, sorting and ownership on one thread | Native exit 42 |
| [object](../compiler/backend/object/src/lib.rt) | Object serialization, machine code and damage checks | Native exit 42 |
| [memo](../compiler/base/memo/src/lib.rt) | Windows target, fill a memo twice and read the first value | Native exit 42 |
| [bootstrap_arc](stage0/bootstrap/arc.rt) | Share file ranges using the compiler's `SharedBytes` type | Native exit 42 |
| [file_header](../compiler/cli/header/src/lib.rt) | Windows target, header and version round trip | Native exit 42 |
| [bootstrap_args](examples/arguments.rt) | Argument handling in a standalone program | Native exit 42 |
| [bootstrap_files](stage0/bootstrap/files.rt) | Read a source file and round-trip its bytes with the compiler header | Native exit 42 |
| [bootstrap_disk](stage0/bootstrap/disk.rt) | Run selected compiler disk functions on a file with a length footer | Native exit 42 |
| [bootstrap_diagnostics](stage0/bootstrap/diagnostics.rt) | Format values and check the compiler's success status | Native exit 42 |

The full runtime supports derived `Debug`, `PartialEq` and `Eq`. It
now supplies `std::sync::KeyedOnce` and `std::marker::Model`.
The `split_at_checked`, `std::fs::File` and `std::io::Write` probes now
produce MIR.

## Bootstrap argument handling

```powershell
./rattle/windows-arm64/stage0/BootstrapReadiness.ps1 -Probe bootstrap_args
./rattle/windows-arm64/stage0/TestArguments.ps1
```

The [example](examples/arguments.rt) follows the [bootstrap entry point](../compiler/cli/bootstrap/src/main.rt)
through `std::env::try_args()`, `arguments.skip(1).collect()` into
`Vec<String>` and passing `&words` to a function returning `ExitCode`.
It echoes the words so the test can check the UTF-8 bytes from Windows.
The test exercises empty and quoted arguments, Unicode, invalid UTF-16,
long inputs and cleanup of owned strings. The [Windows entry check](stage0/src/Lib.antt)
allows the runtime's `ExitCode` alongside the usual `u8`.

The example does not parse compiler options, access files or start a
compiler worker pool. Those steps still need the `cli` and `pool` crates.

## Native compiler file headers

```powershell
./rattle/windows-arm64/stage0/BootstrapReadiness.ps1 -Probe file_header
```

The [test program](stage0/bootstrap/file_header.rt) uses the upstream
`Header::to_bytes`, `Header::split`, `push_versions` and `split_versions`.
It compares the serialized bytes with a fixed example, then reads them
back and checks that the trailing payload is intact. It covers empty and
258-byte version blocks, malformed headers, oversized lengths and every
truncated prefix of the example. Any failure stops the readiness check.

## Reading and writing compiler files

```powershell
./rattle/windows-arm64/stage0/BootstrapReadiness.ps1 -Probe bootstrap_files
./rattle/windows-arm64/stage0/TestFiles.ps1
```

The [file probe](stage0/bootstrap/files.rt) reads a Rattle source file as
UTF-8, creates a new file, writes the upstream header and version framing,
then reopens it and checks the payload. The readiness run leaves
`bootstrap_files/source.bin` under its run directory. The file contains
synthetic version bytes followed by the original source. Producing a
compiled interface still requires the compiler front end.

[TestFiles.ps1](stage0/TestFiles.ps1) checks the exact bytes independently
and exercises empty files, multi-chunk reads and writes, invalid UTF-8,
Unicode names, existing output and missing paths. Its unoptimized build
also checks that all handles and vector buffers are released.

## Reading compiler files by offset

```powershell
./rattle/windows-arm64/stage0/BootstrapReadiness.ps1 -Probe bootstrap_disk
./rattle/windows-arm64/stage0/TestDisk.ps1
```

[BootstrapSources.ps1](stage0/BootstrapSources.ps1) takes the definitions of
`Opened`, `TAIL_LENGTH_BYTES`, `read_head`, `append_from`, `create` and
`is_file` directly from [disk.rt](../compiler/cli/src/disk.rt) and compiles
them with a [Windows harness](stage0/bootstrap/disk.rt). The harness writes
a 131,073-byte head, a four-byte tail and an eight-byte length, replaces an
existing output, reads back both parts and deletes the file. It checks
metadata, seeks beyond 4 GiB without writing there, and verifies that
successful and short positional reads leave the cursor unchanged.

[TestDisk.ps1](stage0/TestDisk.ps1) also checks exclusive creation with
existing files in optimized and unoptimized builds. The probe covers the
selected definitions only. The full module still depends on Unix extension
imports, executable permissions and other compiler crates.

## Reporting compiler errors

```powershell
./rattle/windows-arm64/stage0/BootstrapReadiness.ps1 -Probe bootstrap_diagnostics
./rattle/windows-arm64/stage0/TestDiagnostics.ps1
```

The [diagnostic probe](stage0/bootstrap/diagnostics.rt) compiles
[`finish`](../compiler/cli/src/lib.rt) with `append_tail`, `append_from`,
`cannot`, `note` and `damaged` from [disk.rt](../compiler/cli/src/disk.rt).
With no arguments it checks decimal limits, captured and positional values,
escaped braces and the success exit code.

[TestDiagnostics.ps1](stage0/TestDiagnostics.ps1) passes a missing path
through `append_tail`, which uses `map_err` to build a report for `finish`.
The test checks the error message, exit code 1 and empty stdout. Notes
must reach stderr and exit successfully. The test compares redirected UTF-8
bytes at both optimization levels. A [test adapter](stage0/bootstrap/stderr.c)
captures UTF-16 console writes, simulates short writes and tests a missing
stderr handle. The compiler's full diagnostic renderer still needs other
crates and formatting features such as padded hexadecimal.

## Compiler limits, tables and diagnostics

```powershell
./rattle/windows-arm64/stage0/TestLimits.ps1
./rattle/windows-arm64/stage0/BootstrapReadiness.ps1 -Probe base_span
./rattle/windows-arm64/stage0/TestBase.ps1
./rattle/windows-arm64/stage0/BootstrapReadiness.ps1 -Probe base_reports
./rattle/windows-arm64/stage0/BootstrapReadiness.ps1 -Probe base_source
./rattle/windows-arm64/stage0/BootstrapReadiness.ps1 -Probe base_index
./rattle/windows-arm64/stage0/BootstrapReadiness.ps1 -Probe base_filter
./rattle/windows-arm64/stage0/BootstrapReadiness.ps1 -Probe base_item
./rattle/windows-arm64/stage0/BootstrapReadiness.ps1 -Staged -Probe base
```

[TestLimits.ps1](stage0/TestLimits.ps1) builds the two lemma crates and all
five source files of `compiler/limits`. Only the target declaration changes
in the temporary copy. The [test program](stage0/bootstrap/limits.rt)
checks default settings, minimum search depth, saturating multiplication,
128-bit constants and the name and message of a limit. It runs the same
LLVM at `-O0` and `-O2`.

The separate `base_span` test exercises named and tuple fields.
[TestBase.ps1](stage0/TestBase.ps1) runs six programs with allocation
checks at both optimization levels.

* The [key filter test](stage0/bootstrap/filter.rt) uses the complete
  [`key_filter` module](../compiler/base/src/key_filter.rt). It exercises
  disabled filters, shared clones, repeated inserts, wraparound and
  false positives. A separate [Windows harness](stage0/bootstrap/race.c)
  starts 16 workers that share a filter and set distinct bits in one
  atomic word. The last worker checks all 16 IDs. The test runs 16 fresh
  processes per optimization level and checks that only the published
  filter's two allocations remain live in each process.
* The [index test](stage0/bootstrap/index.rt) uses the complete `item_index`,
  `item_index/fixed` and `occurrences` modules. Two IDs collide in the
  initial table. The test removes the first ID, looks up the second and
  forces multiple resizes. It checks insertions into a full `FixedIndex`
  and follows repeated IDs through `Occurrences`. Separate runs check
  that an overflowing capacity and a reserved position reach the compiler's
  `table_is_full` function and exit with status 256.
* The [reports test](stage0/bootstrap/reports.rt) uses the complete `span` and
  `diagnostics` modules. It checks insertion order, equality through an
  `Eq` bound and debug formatting for `Vec<(Span, String)>`. Shared reference
  counts check when vector growth, truncation, clearing and reuse drop elements.
* The [source file test](stage0/bootstrap/source.rt) uses the complete `span` and
  `source` modules with `limits`. It checks byte offsets relative to an
  origin, columns measured in Unicode scalar values, blank lines, empty
  files and offsets past the end. Separate runs verify that indexing
  inside a character or past the end exits with status 256.
* The [base values test](stage0/bootstrap/base.rt) uses staged `limits` and the
  complete `id`, `checked`, `small_vec`, `boxed`, `snapshot`, `name` and
  `buckets` modules. It checks typed lookup, cloning and mutation of
  `IdVec`, the inline-to-heap transition in `SmallVec`, marker sizes,
  ordering, generic hashing, box cloning, names and bucket lookup.

The filter, index and base values tests extract the `ItemId` definition,
model and bit conversions from [item.rt](../compiler/base/src/item.rt)
and omit the claim log. Stage 0 erases the ghost members of `Owns` and
`Model`.

The [claims test](stage0/bootstrap/claims.rt) builds all 14 top-level
modules together as the `base` library, including the original
[claim log](../compiler/base/src/item/claims.rt). The staged build uses
the direct dependencies from `BUILD.bazel`. Only the target declarations
of the temporary `limits` and `base` copies change. The program imports
the library through its public API. It checks known root and child IDs,
formats `app::main`, and compares paths built two ways. It reads back
empty, eight-byte and nine-byte names, including binary data, without
assuming a log order. Calling `start_claims` again must preserve the log
and drop the rejected value. Only the two buffers owned by the global
log may remain allocated when the program exits.

## Calling-thread pool

```powershell
./rattle/windows-arm64/stage0/TestPool.ps1
```

[The Windows adapter](stage0/bootstrap/pool/lib.rt) caps the compiler
pool at one thread. It uses [agenda.rt](../compiler/pool/src/agenda.rt)
and the original `chunk::map_in_order` function. Jobs can enqueue more work
and run nested maps. The Windows runtime provides a spin lock for short
critical sections. The job itself runs after the guard releases the lock.

This profile omits the upstream worker queue and thread startup. Requests
to grow the pool leave the thread count at one. The native test checks the
empty, ordered, nested and dismissed cases. It does not test contention.

The [parallel test](stage0/TestParallel.ps1) runs all four files in
[parallel](../compiler/pool/parallel/src) with the same pool. It checks
4,096 keys over four shards, replacement and rehashing, removal of
duplicate search results, hash ordering and the last shared owner.

## Compiler input files

```powershell
./rattle/windows-arm64/stage0/TestDriverFiles.ps1 -StageCache ./rattle/windows-arm64/build/compiler-cache
```

[driver/files](../compiler/driver/files/src/lib.rt) uses the same
`Files` trait for disk reads and an in-memory source tree. Its Windows
test reads a binary file through a Unicode path, checks missing files
and directories, and checks that `a` and `./a` remain distinct in memory.
Removing a path from the in-memory map must keep all other paths
reachable after collisions and table growth. The test removes half of
512 paths and verifies every lookup with heap and handle accounting.

## Native source parser

From `rattle/windows-arm64` in a full checkout, run

```powershell
$cache = './build/compiler-cache'
./stage0/New-BootstrapSources.ps1
$parser = ./stage0/BuildSyntax.ps1 -StageCache $cache
& $parser.Executable examples/stage0.rt
./stage0/TestParser.ps1 -Parser $parser.Executable -BootstrapSource
./stage0/TestParser.ps1 -Parser $parser.Executable -CompilerSource
./stage0/TestSyntax.ps1 -StageCache $cache
```

[BuildSyntax.ps1](stage0/BuildSyntax.ps1) compiles all 51 files of
[compiler/syntax](../compiler/syntax/src/lib.rt) with Stage 0. The
Windows runtime implements the byte comparisons used by the lexer with
scalar operations. The [command](stage0/bootstrap/rattle-parse.rt) calls
`parse_file`, walks nested modules, traits, impls and extern blocks, then
calls `parse_body_text` for each function body. It recycles the parser's
scratch space. Item offsets are file-relative and body offsets are
relative to the body. This checks syntax before expansion, resolution
and type checking.

The source tests accepted all 2,174 bootstrap files and all 4,251 files
in the full compiler graph. They also check diagnostics for malformed
items, nested bodies, missing input and invalid UTF-8. The unit test
checks parsed nodes and Unicode escapes with allocation and handle
accounting at `-O0` and `-O2`. The portable kit includes the command
and the 51 syntax sources for a smaller test.

## Larger compiler tests

[The compiler test driver](stage0/TestCompilerCrate.ps1) reads the same
dependency lists from `BUILD.bazel` as the inventory. It uses the Windows
runtime and the calling-thread pool. Each source crate is copied into a
fresh directory, where its Linux target gate is replaced for the test.
Use the following commands from `rattle/windows-arm64` in a checkout
or extracted kit. Add `-MirOnly` to stop before LLVM and native execution.

```powershell
$cache = './build/compiler-cache'
./stage0/TestCompilerCrate.ps1 types -StageCache $cache
./stage0/TestCompilerCrate.ps1 expansion -StageCache $cache
./stage0/TestCompilerCrate.ps1 traits -StageCache $cache
./stage0/TestCompilerCrate.ps1 layout -StageCache $cache
./stage0/TestCompilerCrate.ps1 foreign -StageCache $cache -BatchesPerCheck 4 -ArenaNodes 20000000
./stage0/TestCompilerCrate.ps1 field_order -StageCache $cache -BatchesPerCheck 4 -ArenaNodes 20000000
```

These builds require considerably more memory than the small probes.
Run one at a time. The checker uses a 14 million node arena and an
8 GiB evaluation limit per invocation. Memory for the checker process,
driver and native toolchain is additional. The driver prints the work
directory at the start. Only reuse trusted local caches.

The types program exercises both interner lookup tables with 512 entries,
then checks child order, level arguments, invalid children, table reuse,
inference checkpoints, numeric defaults and unresolved type variables.
The 121-file types build passed at `-O0` and `-O2` with allocation
and handle checks. The LLVM emitter permits up to 4,096 distinct
specializations per definition and 65,536 in total. Previously, a
single 4,096-entry limit covered the entire compiler graph.

The traits program checks the compiler's built-in rules for copying,
dropping and sending values and references across threads. All 1,197
items in the 58-file traits crate translated. The test passed at
`-O0` and `-O2` with allocation and handle checks.

The expansion program checks which declarations survive Windows and
Linux target selection, including file-level conditions, test removal
and a malformed condition. It gives the expander a scope with one local
macro and checks the resulting function's name and a mismatched call.
It does not resolve macro imports from a crate graph. All 39 upstream
expansion files compiled and the test passed at `-O0` and `-O2` with
allocation and handle checks.

The layout program checks field permutations, reserved values of
booleans and non-null pointers, 128-bit array elements and the signed
size limit. All 31 files compiled and the program passed at `-O0` and
`-O2` with allocation and handle checks.
The upstream [layout library](../compiler/backend/abi/layout/src/lib.rt)
specifies the x86-64 layout rules. Executing these algorithms on ARM64
does not establish an ARM64 ABI proof.

The foreign-call test compiles all 116 items from the five files in
[foreign](../compiler/backend/abi/ffi/foreign/src/lib.rt). It checks
adapter naming, the shim header and how a function's ID is encoded in
a crossing constant. It rejects a truncated header and a missing
payload. It does not call an external Rust library.

The field-ordering test then adds layout and the 100 items in the six
[field order](../compiler/lower/order/src/lib.rt) files. A record with
fields of types `u8`, `u64`, `u8` occupies 16 bytes when the compiler
may group the private bytes, and 24 bytes when the representation
requires declaration order. Both tests passed on ARM64 Windows at
`-O0` and `-O2` with allocation and handle checks.

## Compiler type system

```powershell
$cache = './rattle/windows-arm64/build/compiler-cache'
./rattle/windows-arm64/stage0/TestTypeSupport.ps1 -StageCache $cache
./rattle/windows-arm64/stage0/TestTypeValues.ps1 -StageCache $cache
./rattle/windows-arm64/stage0/BootstrapReadiness.ps1 -Probe types -StageCache $cache
```

The native runtime test checks the operations the compiler uses to track
inference and walk types. The Windows `Cell` stores a copyable value
inside the runtime's `UnsafeCell`. It has no `Sync` implementation.
The `BTreeSet` subset uses a sorted vector. Lookup uses binary search
and insertion can move all later keys. Iterator pairs stop when either
side runs out of elements. Other checks cover copy-on-write updates,
signed 128-bit overflow, narrowing conversions, hash map reuse and UTF-8
string splitting at character boundaries.

The second test compiles the original `full_name.rt`, `head.rt`,
`head/wide.rt` and `level.rt` modules with the upstream base and encoding
crates. It checks every signed and unsigned byte tag, a wide constant
with bit 127 set, a counted Unicode path and all eight packed level
positions. Both tests run with heap accounting at `-O0` and `-O2`.

The last command is an opt-in MIR probe for all 121 files of
[compiler/types](../compiler/types/src/lib.rt). It uses the same cached
encoding and pool dependencies as the object build, then adds parallel,
memo, walk and types. It runs with an 8 GiB evaluation limit and 160
items per translation batch. The larger term table requested with
`-ArenaNodes 14000000` lets AnTT print the 3,329 resolved items.
Read the probe status in `probes.json`. A `Rejected` result identifies a
compiler feature that still needs work.

## From a typed function to a Windows executable

The lowering test starts with the upstream [body writer](../compiler/body/src/writer.rt).
It declares a local, assigns the sum of two byte constants and returns
the result. The test passes this function through `known::admit_unproved`
and [lowering](../compiler/lower/src/entries.rt), then inspects and
serializes the resulting `mir::PackedFunction`. This exercises the
boundary after type checking and elaboration. The input is constructed
in memory and has no proof. The two optimization levels must produce
the same serialized MIR.

```powershell
$opts = @{
    StageCache = './build/compiler-cache'
    ModuleCache = './build/checker-cache'
    ArenaNodes = 24000000
    BatchesPerCheck = 4
}
./stage0/TestCompilerCrate.ps1 lower @opts -Emitter $backend.Executable
```

With a native backend the driver compiles both serialized results,
runs the AnTT model on each PE and checks both native results against
42. The [34-file lowerer](../compiler/lower/src/lib.rt) test passed
at `-O0` and `-O2` on ARM64 Windows. The 96-byte packed function,
object and executable were each identical between the two runs.
The extracted kit finds the bundled backend automatically. In a checkout
build `$backend` as shown under [Packed MIR input](#packed-mir-input).
Omitting the emitter in a checkout stops after the MIR comparison.

## Borrow checker

```powershell
./stage0/TestCompilerCrate.ps1 borrowck @opts
```

This uses the same options and cached dependencies through `known` as
the lowering test. The test compiles all 82 files of the [borrow
checker](../compiler/borrowck/src/lib.rt), with the target declaration
changed to Windows ARM64. It builds typed bodies with a named,
immutable local and checks both the declaration and use spans of
`UseOfUnassigned` and `AssignedTwice`. It also asks for the solution
of a valid function and reuses the same scratch storage after errors.
All 2,350 items translated. The native tests and allocation checks
passed at both optimization levels. Stage 0 does not automatically
apply the borrow checker to the programs it compiles.

## Name resolution

```powershell
# From rattle/windows-arm64 with the multi-query AnTT checker
$opts = @{
    StageCache = './build/compiler-cache'
    ModuleCache = './build/checker-cache'
    BatchesPerCheck = 8
    ArenaNodes = 28000000
}
./stage0/TestCompilerCrate.ps1 resolve @opts
```

This compiles all 185 [resolver](../compiler/resolve/src/lib.rt) files,
changing only the root target. The build reuses the same 18 preceding
libraries as the type checker. Five declaration groups share the import
pass. All 4,646 items translated in 59 batches. The test uses the
compiler's parser, `resolve_crate` and `Interface` to resolve an imported
tuple struct, diagnose an unknown type, export a public function and
reject an incompatible target in a downstream crate.

The native executable and allocation checks passed at `-O0` and `-O2`.
The pool uses one thread. Use trusted directories for both caches.
The 8 GiB limit applies to one evaluation. It does not bound the combined
memory used by AnTT, PowerShell and the linker. The build writes several
hundred megabytes of intermediate files.

## Body type checking

```powershell
./stage0/TestCompilerCrate.ps1 typeck @opts
```

With the same options as name resolution, this adds the 91 files of
[the body type checker](../compiler/typeck/src/lib.rt) to the same
dependency graph. The native test resolves two functions and creates
a trait solver, body scope and inference state for each. It checks
that returning a `u8` parameter succeeds and returning `true` for the
same result type yields `MismatchedTypes`. All 2,301 items translated.
The test and allocation checks passed at both optimization levels.

## Elaboration

The combined build includes all 120 files of
[elaborate](../compiler/elaborate/src/lib.rt). Its 2,988 items translated
in 38 batches. Elaboration turns a type-checked tree into typed bodies
for borrow checking and lowering. The Windows build uses the upstream
sources with the crate target changed. In a staged copy of the
[held-trait solver](../compiler/traits/held/src/rules.rt), the import of
`BinaryHeap` points to a [local max-heap](stage0/bootstrap/heap.rt).

```powershell
# From rattle/windows-arm64
./stage0/TestElaborationSupport.ps1 -StageCache ./build/compiler-cache
```

This smaller test covers heap operations with duplicate keys, stable
sorting of signed enum discriminants, inclusive ranges ending at
`usize::MAX`, checked subtraction, mutable subslices and resizing nested
vectors. It runs with allocation checks at `-O0` and `-O2`.

## Resolver operations

```powershell
$cache = './rattle/windows-arm64/build/compiler-cache'
./rattle/windows-arm64/stage0/TestResolverSupport.ps1 -StageCache $cache
./rattle/windows-arm64/stage0/TestTypeValues.ps1 -Resolver -StageCache $cache
```

The runtime test covers signed 128-bit hash keys, reverse integer ranges,
mutable slice iteration, masks wider than 64 bits, checked signed
arithmetic, stable sorting, ordered vector removal, `std::ops::Range`,
map equality across insertion orders, four-field header keys, borrowed
option slices, atomic flags, borrowed and owned collection extension,
map iteration, one-time
initialization and the fixed-width hexadecimal values used in shim
names. The ordered map stores key-value pairs in a sorted vector.
Insertion and removal can move all later pairs. The range iterator
borrows the suffix starting at the first key at or above the bound.

The second command builds the compiler's [decimal parser](../compiler/resolve/src/body/decimal.rt)
with its `FloatTy` import redirected to the original type module.
It extracts `ArithmeticOp` and five integer evaluation functions from
[constant.rt](../compiler/resolve/src/constant.rt) and
[operator.rt](../compiler/syntax/src/operator.rt). The test checks ties
to even, signed zero, subnormal numbers, invalid shifts, integer limits
and the rounding difference between division and right shift. These
checks cover numeric evaluation independently of name resolution.

## Compiler argument parsing

```powershell
./rattle/windows-arm64/stage0/TestCliArguments.ps1 -StageCache ./rattle/windows-arm64/build/compiler-cache
```

[ArgumentSources.ps1](stage0/ArgumentSources.ps1) imports the option parser
and checks from [arguments.rt](../compiler/cli/src/arguments.rt). It also
imports the upstream tests enum and stack limit. The unused method that
constructs an x86 runtime configuration is omitted. The Windows adapter
uses the runtime's string and character patterns for separators and
checks the parser's ASCII identifiers directly in the UTF-8 bytes. The
parser test runs the compiler's `finish` on errors. It covers conflicting
flags, output collisions, Unicode values, editions, feature ownership,
environment variables, thread counts and the boundary of a 64-bit seed.

## Objects and executable output

```powershell
$cache = './rattle/windows-arm64/build/compiler-cache'
./rattle/windows-arm64/stage0/TestParallel.ps1 -StageCache $cache
./rattle/windows-arm64/stage0/TestObject.ps1 -StageCache $cache
./rattle/windows-arm64/stage0/TestExecutable.ps1 -StageCache $cache
```

The [object test](stage0/bootstrap/object.rt) stores ARM64 instructions
in the upstream object format, reloads the function and foreign import,
and rejects an out-of-bounds relocation, damaged data and empty input.
The object crate treats instructions as bytes. Its existing relocation
rules and generated stubs still target x86.

The [publication test](stage0/bootstrap/executable.rt) uses the upstream
`Rope`, sparse-file buffering and CLI executable functions. Windows uses
an exclusive seekable file, omits Unix mode bits and removes its own
partial file on failure. The test covers a conflicting staging name,
a failed replacement, Unicode paths, a long run of zeros and a real
Stage 0 executable. It compares all bytes before running the copy.

## Compiler MIR storage

```powershell
./rattle/windows-arm64/stage0/TestMir.ps1 -StageCache ./rattle/windows-arm64/build/mir-cache
```

[The MIR test](stage0/bootstrap/mir.rt) builds all 20 files of
[compiler/mir](../compiler/mir/src/lib.rt) and their dependencies with
Windows Stage 0 core and std. It packs a function with a nested block and
a constant exceeding 64 bits, reloads it and walks the statements in
preorder. The same damaged payload must fail immediately as a packed
function and only at load time as a stored function. A hash map
distinguishes signed and unsigned 128-bit types.

The reference compiler resolves 903 items and translates them in three
batches. The test uses `-StackReserveMiB 32` for large unoptimized frames.
Windows commits stack pages on demand. The executable exercises the compiler's representation of MIR.
It does not compile another source program or prove an ARM64 theorem.

## Compiler stack

```powershell
./rattle/windows-arm64/stage0/TestStack.ps1
```

The [stack test](stage0/bootstrap/stack.rt) compiles the complete
[stack crate](../compiler/base/stack/src/lib.rt) and limits with the
Windows collections profile. It checks last-in first-out order, shared
ownership and cleanup when frames remain on the stack. A second test
runs 100,000 steps with alternating tail calls and saved continuations.
The checked allocator must report no leaks at both optimization levels.

## Compiler tree traversal

```powershell
./rattle/windows-arm64/stage0/TestWalk.ps1
```

[The walk test](stage0/bootstrap/walk.rt) builds all eleven files of
[walk](../compiler/base/walk/src/lib.rt). It switches from linear search
to hash-based membership, visits distinct values in order and moves
owned child results through a binary tree. The final reference count and
the checked allocator catch leaked or prematurely released results.

## Compiler encoding

```powershell
./rattle/windows-arm64/stage0/BootstrapReadiness.ps1 -Probe encoding
./rattle/windows-arm64/stage0/TestEncoding.ps1
```

[TestEncoding.ps1](stage0/TestEncoding.ps1) compiles all 16 source files
of [encoding](../compiler/encoding/src/lib.rt). The staged build saves
the runtime, two lemma crates, limits, base and encoding before compiling
the [test program](stage0/bootstrap/encoding.rt). Only the temporary root
target declarations of limits, base and encoding change.

* The test checks the bytes of `app::main` against a fixed vector, reads
  back its names and ID, and verifies errors for checksum damage, malformed
  UTF-8, noncanonical lengths, truncation and trailing bytes.
* It decodes a shared value at a nonzero offset and checks reference counts.
  The page test writes records out of key order, requests a page twice,
  fills the catalog from memory and reads the expected record.
* The text test builds a phrase dictionary and decompresses a repeated
  string. It exercises a function pointer passed to `Option::and_then`.
  Additional checks cover hash collisions, stable sorting, partially
  consumed owning iterators and packed numbers.

The test links the generated LLVM at both optimization levels with the
allocation and file handle counters. All buffers must be released at exit.

## Compiler memoization

```powershell
./rattle/windows-arm64/stage0/BootstrapReadiness.ps1 -Probe memo
./rattle/windows-arm64/stage0/TestMemo.ps1
```

The [memo probe](stage0/bootstrap/memo.rt) uses the upstream
[`Memo` crate](../compiler/base/memo/src/lib.rt) with its target changed in
a temporary copy. It checks an empty cell, a successful fill, return of
the rejected value from `KeyedOnce::set`, and the identity of the reference
returned by repeated calls to `Memo::fill`. The latter drops a spare value
when the first is already visible. If another thread is still publishing,
upstream `Memo::fill` deliberately leaks the spare box to avoid waiting.

[TestMemo.ps1](stage0/TestMemo.ps1) checks allocation balance in the
sequential cases, including `SetOnce` and a vector of atomic words.
A separate [Windows harness](stage0/bootstrap/race.c)
starts 16 threads in the same [Rattle program](stage0/bootstrap/race.rt).
It supplies a distinct candidate to each thread through a test replacement
for the decimal argument function. Each race requires one winner and 16
consistent reads of the winner's fields and byte buffer. Every thread
sets its own bit with `fetch_or` and increments a counter with `fetch_add`.
The last thread to increment must observe all 16 bits. The threads also
repeatedly clone and drop the same `Arc`. The harness expects only the
static winner's allocation and buffer to remain. It runs 16 fresh processes
at each of `-O0` and `-O2`. This exercises concurrent `KeyedOnce` publication. It
does not check the compiler's leak path or prove concurrency properties.
Stage 0 erases the ghost members of `Model` and `Suits` during compilation.

## Staged crate compilation

```powershell
./rattle/windows-arm64/stage0/BootstrapReadiness.ps1 -Staged -Probe memo
./rattle/windows-arm64/stage0/BootstrapReadiness.ps1 -Staged -Probe bootstrap_arc
./rattle/windows-arm64/stage0/TestArc.ps1
./rattle/windows-arm64/stage0/TestStageCache.ps1
```

[Stages.ps1](stage0/Stages.ps1) runs one checker job at a time. The
`memo` probe saves the Windows runtime, `std_lemmas`, `goal_lemmas` and
`memo` in four successive AnTT modules before compiling the application.
Each process reads the preceding module with the resolved items, MIR
definitions and runtime bindings. By default the driver regenerates them
on each build. Memory and disk use grow with the cumulative state.

PowerShell loads [SourceText.cs](stage0/SourceText.cs) with `Add-Type`.
It encodes printable ASCII and line feeds using the reference prelude's
`text`. Quotes and backslashes are escaped. All other source bytes are
decimal integers. Large item tables also use `text` for complete ASCII
lists. The [round-trip test](stage0/TestSourceText.ps1) checks both
encodings in AnTT, including all 256 byte values. It requires the checker
with multi-name `nf --whole` support.

For `-Staged -Collections`, the runtime build writes a temporary
`RuntimeCore.antt` and starts a fresh process for `std`. This avoids
keeping both crates' elaboration work in one checker process. Layer 0
still includes both libraries. Its cache key covers both sets of sources.

Use `-Staged -BatchSize @{ mir=320 }` with a library named `mir` to
resolve its headers in one checker process and translate at most 320
items per process. Each batch sees all items. Once every batch succeeds,
the reference checker checks layouts against the complete definitions.
Name resolution, each translation batch and the final link must still
fit the checker limits.

To keep bodies out of the following crates' checkpoints, add
`-StreamBatches` and specify a batch size for the final library.
For example, `-BatchSize @{ syntax=160; encoding=300; expansion=120 }`
streams all three libraries. Streaming starts at the first library
with a batch size. Any intermediate library without its own setting
uses 160 items per batch.

For a large library, `-SplitNames resolve` with `-StreamBatches` and
`-BatchSize @{ resolve=80 }` checks declarations and resolves imports
in a separate AnTT process. The driver saves the new items and indexes
in `ImportedN.antt`. The next process restores access to earlier items
and checks headers before translating any bodies. Both steps use the
same [reference passes](../reference/src/Names/Crates.antt) as the
combined build. A cached import checkpoint can survive a failed header
check. Supply an explicit batch size for each name in `-SplitNames`.

For crates with many modules, `-DeclarationGroups @{ resolve=@(9,3,3,1) }`
adds checkpoints inside the declaration pass. Each number counts
consecutive top-level items in the parsed root, including inner
attributes. A final group always consumes the rest. The compiler reads
the entire root for dialect and target checks, declares each selected
module with its children in source order, then resolves the combined
list of pending imports and macro calls. This preserves forward imports.
The cache key includes the group sizes. `TestArc.ps1` compares the result
with a single pass and also checks a missing re-export.

The driver translates each group against its crate's resolved item
table. It writes the original MIR and instruction blocks to disk as
it goes. Before resolving the next crate, the layout pass
uses the signatures, including all generic terms and local types. The
reference [layout check](../reference/src/Checks/Layouts.antt) needs
only these fields and the linked declarations. The driver joins the
application, library fragments, earlier dependencies and built-in glue
in the same order as the reference compiler. It can reuse cached earlier
dependencies. With `-StageCache`, it also saves the resolved items in
`PendingN.antt` and individual fragments as they finish. A later build
can recover a damaged checkpoint while retaining valid fragments.
Advancing to another crate keys the checkpoint on the preceding state,
its translated signatures, the new sources and their import visibility.
The application and final layout check run on every build.

The default evaluates one batch per AnTT process. With a checker
that accepts several names in `antt nf --whole`, use
`-BatchesPerCheck 4` on a streamed build to load one snapshot for up
to four consecutive batches. Each query has its own evaluator limit.
The driver keeps the same per-batch cache entries. If the checker
stops on a resource limit, the driver discards the group's output
and retries in separate processes. `TestStageCache.ps1 -Grouped`
compares the output and injects a partial response to test recovery.

When AnTT reports a resource limit for a fragment, the driver halves
the number of items and retries at the same offset. A single item that
exceeds the limit still fails. On the next build the cache can supply
the smaller fragments directly. A rejected definition stops the build.
Pass the offset reported by the driver to
`InspectPending.ps1 -Skip` against the original `PendingN.antt`.

For repeated translation against the same large snapshot, pass
`-ModuleCache <directory>` with `-StreamBatches` to let AnTT reuse
elaborated modules between fragment checks. The default passes
`--no-cache`. Use a trusted local directory. AnTT accepts cached
kernel items on trust and reports this in the fragment logs. The
driver restores the caller's `ANTT_CACHE_DIR` after each invocation.
Name resolution, header and final assembly checks still use
`--no-cache`. This is separate from the cache of finished translations.

Use `-StageCache <directory>` with `-Staged` to reuse completed dependencies
from a trusted local directory. Only use a cache you control. The key
covers the checker, staged driver, mounted projects, target, runtime,
crate sources, dependency visibility and batch sizes. The application
is always rebuilt. Content digests detect damaged files. They cannot
authenticate a cache supplied by someone else. Delete the cache directory
when you no longer need its entries.

[TestArc.ps1](stage0/TestArc.ps1) extracts the `SharedBytes` definition,
its methods and its `Model` and `Clone` implementations from
[shared.rt](../compiler/encoding/src/shared.rt). It checks that a slice
survives its original owner, verifies reference counts and compares MIR,
instruction selection and LLVM byte for byte across single-pass, staged
and streamed builds. A second comparison includes two streamed crates
with separate import and header checks and a generic call across their
boundary. The grouped cache test also damages a saved header checkpoint
and checks that the import pass is reused. The cache test injects a
resource failure and checks that smaller batches give identical output.
The [full encoding test](#compiler-encoding) also checks the shared decoder
with the actual upstream module.

### Inspect a rejected batch

If a batched translation fails after resolving names, the last
`PendingN.antt` still holds the unprocessed items. Point the inspector
at that file. Use the same batch size as the failed step or a smaller
range with `-Skip` and `-Count`. For a wider range, `-Count 701`
with `-BatchesPerCheck 4` loads the snapshot once and inspects four
contiguous ranges with independent evaluation limits. This option
requires a checker with multi-name `nf --whole` support.

```powershell
./rattle/windows-arm64/stage0/InspectPending.ps1 ./output/src/Pending10.antt -Count 220
```

The inspector reruns each definition in the selected range against the
same resolved items and prints its ID, name, parent and failure. It loads
only the item table, leaving previously compiled MIR on disk. It works
in a separate folder and leaves the original checkpoint and cache intact.
It cannot diagnose a failure before name resolution.

## Next milestones

1. **Build the command line.** `rattle-build` is a small program around the
   driver. The upstream [command](../compiler/cli/rattle) also resolves
   packages, keeps outputs and starts other steps.
2. **Generate Windows code in Rattle.** The [driver](../compiler/driver/src/outputs.rt)
   selects `X64Linux` and the [backend](../compiler/backend/codegen/src/program.rt)
   selects Linux startup. The [ARM64 backend](stage0/bootstrap/arm64) here
   covers a small subset. Until it covers the language, `mir-native` and clang
   are trusted.
3. **Check the proofs.** The full compiler links a Rust AnTT image through
   the upstream Linux build. That integration needs a Windows equivalent.
