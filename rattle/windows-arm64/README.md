# Native ARM64 Windows experiment

This is a small compiler for a subset of Rattle syntax. AnTT checks the A64
instructions and execution result for each submitted program. The PowerShell
driver uses LLVM MinGW to assemble and link an ARM64 Windows console executable.
The self-hosted compiler still emits x86-64 Linux code. The Windows
experiment uses separate drivers and keeps the Linux verification theorem.

The compiler's front end [builds itself on Windows ARM64](Bootstrap.md#the-compiler-builds-itself),
with a standard library that calls Windows directly. LLVM makes the machine
code, and proofs aren't checked. The [bootstrap report](Bootstrap.md) has
the details, and what is left.

### Compile with a front end and backend written in Rattle

The [native source compiler](Bootstrap.md#native-source-compiler) uses
27 Rattle libraries, including the upstream resolver, type checker,
elaborator, borrow checker and lowerer. In a portable kit built with
`-WithCompiler`, run the following from `rattle/windows-arm64`.

```powershell
./CompileArm64.ps1 examples/stage0.rt -Compiler ./tools/rattle-compile.exe -Run
./stage0/TestNativeCompiler.ps1
```

This compiles trusted single-file programs in the Direct subset.
The example returns 42 on Windows and in AnTT. No installed Rust or
LLVM toolchain is needed to run it. Stage 0 and LLVM still build the
compiler tools themselves.

### Compile with the reference front end

In PowerShell from `rattle/windows-arm64`, build the backend once using
the Stage 0 LLVM toolchain. The [portable kit](Portable.md) includes the
compiled backend and accepts the second command without `-Emitter`.

```powershell
$backend = ./stage0/BuildArm64Backend.ps1 -StageCache ./build/compiler-cache
./CompileArm64.ps1 examples/stage0.rt -Emitter $backend.Executable -Run
./stage0/TestArm64Backend.ps1 -StageCache ./build/compiler-cache
```

[CompileArm64.ps1](CompileArm64.ps1) runs the AnTT reference front end
and passes its Direct instruction list to a native [Rattle
backend](stage0/bootstrap/arm64). The backend resolves direct calls and
block exits, encodes ARM64 instructions and writes a PE32+ image with
packed unwind records. The adapted bootstrap CLI emits a single Rattle
object with `object --baseline` and reads it back with `link --unproved`.
It uses the compiler's `Code`, `Rope` and adapted CLI writer.
The model runs the resulting file before publication. No
assembler or linker is invoked during this path.

The Direct subset uses byte arithmetic, comparisons, conditionals,
loops, at most eight register arguments and up to 120 frame slots.
Packed unwind records limit each function to 2,047 instructions.
These executables have no imports. The test compares the code and unwind
records with the original Clang path and checks rejected programs.
The backend cannot yet compile its own source.

For trusted programs in the [packed MIR format](Bootstrap.md#packed-mir-input),
the backend also selects the instructions in Rattle. Run
`./stage0/TestPackedMir.ps1 -StageCache ./build/compiler-cache` to build
a packed example and check its result against the model and Windows.
The portable kit includes the example as `examples/loop.rmi`.

### Other compilation paths

[Stage0.ps1](#reference-front-end-and-mir) is a second way to compile small
programs. It uses the upstream Rattle reference front end to produce typed
MIR and a Windows backend to turn the MIR into a native executable.
The [Windows runtime example](#windows-runtime-and-streaming-zlib) reads
binary input, updates an Adler-32 checksum and writes a zlib stream using
stored blocks. The [Huffman test](#upstream-huffman-encoding-and-decoding)
compiles upstream DEFLATE code assignment, lookup tables, prefix decoding
and bit reading through reference MIR. The [raw inflater](#raw-deflate-through-reference-mir)
compiles the upstream inflate crate and decodes mixed streams.
[Zlib.ps1](#zlib-through-reference-mir) builds native compression and
decompression filters with zlib framing and Adler-32 through reference MIR.

For a larger **unverified** dialect, see [compiling zlib](zlib/README.md).
The [independent backend](zlib/LLVM.ps1) reads the original encoder, decoder
and checksum modules and emits LLVM IR for ARM64. The host compiler is written
in Rust. Once built, it can compile the codecs without a Rust toolchain.
For these zlib filters, [optional AnTT checks](zlib/README.md#antt-checks-on-the-linked-filters)
connect decoded ARM64 arithmetic to the Adler-32 block proof and check
the whole checksum routine for arbitrary bytes at 134 selected lengths.
They also cover the buffer bound, stored-block lengths, canonical Huffman
construction, selected decoder paths and padded backreferences.
The earlier rustc extension remains available for standalone programs.
The checked compiler remains the default.

```powershell
./rattle/windows-arm64/Build.ps1 -Source ./rattle/windows-arm64/examples/count.rt -UnverifiedDialect -Run
```

See the [frontend notes](frontend/dialect/README.md) for the scope of each path.

## Build without a Rust installation

Use the [portable kit](Portable.md) with PowerShell 7.4 or newer and ARM64
LLVM MinGW. Extract the archive and run these commands from its root.

```powershell
Set-Location rattle/windows-arm64
./Build.ps1 -Source examples/count.rt -Run
./Stage0.ps1 -Source examples/stage0.rt -Run
./Stage0.ps1 -Source examples/aggregate.rt -Backend LLVM -Run
./zlib/LLVM.ps1 -Verify
./zlib/Test.ps1 -LLVM
./zlib/Benchmark.ps1 -LLVM -Level 6  # Optional, downloads Canterbury and both C baselines
```

The archive contains native ARM64 executables for the checked front end,
zlib front end, MIR to LLVM emitter and AnTT, plus example sources and proof
dependencies. The drivers compile the supplied `.rt` files on the destination machine.
The archive contains no LLVM IR, object files or prebuilt filters. The
`tools` directory selects packaged mode. A missing packaged tool is an
error. The older `-UnverifiedDialect` path and Rust adapter require rustc
and are excluded.

To create the kit on a development machine with the toolchain below,
run these commands from the repository root.

```powershell
./rattle/windows-arm64/New-Portable.ps1 -WithCompiler
./rattle/windows-arm64/TestPortable.ps1 -Smoke
./rattle/windows-arm64/TestPortable.ps1
```

Omit `-WithCompiler` to skip the long build of `rattle-compile.exe`.
The smoke test checks all packaged ARM64 tools, the checker's build ID,
the syntax parser, and both source and packed MIR inputs. It runs without
Rust or LLVM on PATH. The full test also needs LLVM MinGW.

The build produces `rattle/windows-arm64/build/rattle-windows-arm64.zip`
and prints its SHA-256. The test extracts a clean copy into a new directory
under `build`, hides Rust in a child process and runs both compiler suites,
the LLVM build, round trips, linked proofs, mutation tests and native probes.
It leaves the extracted programs available for inspection.

## Build and run

Use PowerShell 7 on Windows ARM64 with Rust's native
`stable-aarch64-pc-windows-gnullvm` toolchain and LLVM MinGW on PATH. The checkout
needs working Git symlinks, including those under `antt/lib`. AnTT requires LF
in its project files and sources, including the modules embedded at build time.
Run these commands from the repository root.

```powershell
cargo +stable-aarch64-pc-windows-gnullvm build --locked --manifest-path antt/Cargo.toml -j 4 -p antt
./rattle/windows-arm64/Build.ps1 -Run
./rattle/windows-arm64/Build.ps1 -Source ./rattle/windows-arm64/examples/count.rt -Run
./rattle/windows-arm64/Test.ps1
./rattle/windows-arm64/TestControl.ps1
```

The example [answer.rt](examples/answer.rt) returns 42 as the process exit code.
To inspect the instructions or run the program again, use the following commands.

```powershell
$exe = './rattle/windows-arm64/build/answer/answer.exe'
llvm-objdump -d $exe
llvm-readobj --unwind $exe
& $exe
$LASTEXITCODE
```

To compile another file, pass `-Source ./program.rt`. Use a simple filename
containing letters, digits, hyphens or underscores. The driver writes a generated
AnTT project, assembly and executable under `build/<basename>/`. Pass `-Checker`
to select a different local AnTT executable. Only use trusted sources and tools.

## Reference front end and MIR

From the repository root, use the release AnTT checker and LLVM MinGW.
The [example](examples/stage0.rt) calls a helper in a loop to add 1
through 6, checks the sum and returns 42. The first command only needs
AnTT. The second runs the linked program in the model and on Windows.

```powershell
./rattle/windows-arm64/Stage0.ps1 -Source ./rattle/windows-arm64/examples/stage0.rt -MirOnly
./rattle/windows-arm64/Stage0.ps1 -Target aarch64-windows -Run
./rattle/windows-arm64/stage0/Test.ps1
./rattle/windows-arm64/stage0/TestTargets.ps1
```

The [AnTT driver](stage0/src/Lib.antt) passes UTF-8 bytes to
[compile_crate](../reference/src/Program/Crates.antt). Rattle's own
grammar, name resolution, typing, elaboration and lowering produce
`RattleLanguage.Syntax.Function` values. Use a safe `fn main() -> u8`.
With the full Windows runtime a safe `fn main() -> std::process::ExitCode`
also works. Both backends supply a minimal `core` containing the
`Copy` language item. The front end needs that trait to recognize scalar reads
through references and array indices. This entry point rejects errors
in definitions even when the program never calls them.

### Module files and library crates

Pass a single file as before, or pass a directory with `main.rt` as its
root. For a directory, the driver supplies the other `.rt` files as
modules to the reference resolver. For example, `mod blocks;` in
`main.rt` loads `blocks.rt`. A `mod tables;` inside `blocks.rt` loads
`blocks/tables.rt`. Use ASCII identifiers for module names.

Use `-Library ./first,./second` to compile additional crates. Each
directory name is its crate name and each root file is `lib.rt`. List
dependencies first. Each crate can use earlier crates, and the program
can use them all. The driver reserves `core`, `std` and `app`. The
reference front end checks each crate for the selected target. The
backend still has to support the definitions in all supplied crates.

With `-Backend LLVM -Staged`, the driver compiles the bundled core and
optional runtime, then each library in order, then the application. Each
step runs in a fresh AnTT process. The generated `src/Layer*.antt` files
hold cumulative compiler state for this build. The last step emits one
LLVM module. For an explicit dependency graph, add
`-Dependencies @{ first=@('std'); second=@('first','std'); app=@('second','std') }`
with `-Runtime`. Core is implicit. Omitted entries retain the usual access
to all earlier libraries. See [staged builds](Bootstrap.md#staged-crate-compilation).

### Target selection

`Stage0.ps1` defaults to `aarch64-windows`. A standalone source can
omit the target list or restrict compilation at the crate root with
`#![targets("aarch64-windows")]`. A list containing both platform names
allows either selection. The reference checks the list of each crate.
For a comparison with the Linux front end, run

```powershell
./rattle/windows-arm64/Stage0.ps1 ./rattle/windows-arm64/examples/answer.rt -Target x86_64-linux -MirOnly
```

Linux output goes to `build/stage0/x86_64-linux/<name>/` by default.
The Windows driver only produces MIR for that target. The MIR header
records the platform returned by the reference front end.

The [target definition](../logic/semantics/language/src/Target.antt)
uses little-endian 64-bit pointers aligned to 8 bytes, maximum integer
alignment of 16 bytes, 4096-byte pages and a conservative 8-byte atomic
width. The freestanding profile disables general system calls, mapping,
threads and thread locals. These flags describe the current runtime.
See the [Windows ARM64 ABI](https://learn.microsoft.com/en-us/cpp/build/arm64-windows-abi-conventions).

The self-hosted resolver recognizes the new name in crate metadata.
Its 2026 edition default remains Linux, and its driver still selects
Linux for code generation and proofs. The self-build changes both
[in a copy](native/Compiler.ps1). Its Rust-dialect conditional
compilation settings are separate from the reference front end.

### Direct backend (default)

Inspect `build/stage0/<name>/` after a build.

- `src/Lib.antt` and `antt-project.json` reproduce the input to AnTT.
- `<name>.mir` contains the normalized list of function IDs and MIR
  functions. `selection.txt` starts with the entry ID and records the
  selected operations. Both are diagnostics, with no stable file format.
- [Emit.ps1](stage0/Emit.ps1) reads the selected operations, writes
  `entry.s` and uses Clang and LLD to assemble and link without a CRT.
  The executable is published as `<name>.exe` only after the
  [PE model](../../arm64-model/README.md#windows-user-processes) returns
  a byte. A failed build can leave an earlier executable in place.

The selector handles direct calls with up to eight scalar parameters,
strict byte addition, subtraction and multiplication, unsigned comparisons,
conditionals, blocks, loops and returns. Each MIR local gets a 4-byte
slot, with up to 120 locals including parameters and compiler temporaries.
Non-escaping scalar storage uses a slot for its contents. Arithmetic
outside the byte range traps. Unsupported operations stop native code
generation. Use `-MirOnly` to inspect functions that the selector rejects.

Use `-Checker` for another AnTT binary, `-Directory` for a dedicated
output directory, `-MemoryGiB` for the front end's per-task AnTT value
limit (default 2), and `-Fuel` for the model step limit (default 4096).
Each invocation uses one checker job and re-elaborates the front end.

**Scope.** Use trusted, well-defined programs. This pilot supports
scalar operations and has no library, general pointers, foreign
calls or system calls. The reference front end does not check contracts
or provide the full compiler's borrow checking. One modeled run of a
linked image cannot establish MIR preservation. The instruction selector
and assembly emitter are experimental. The existing arithmetic certificates
belong to `Build.ps1`. Compiling the Rattle compiler itself still requires
the upstream [bootstrap](../bootstrap/README.md).

### LLVM backend for reference MIR

From the repository root, compile [aggregate.rt](examples/aggregate.rt)
and run it on Windows ARM64. It changes the first of four array elements,
adds the values through a mutable reference to a struct and returns 42.
[adler32.rt](examples/adler32.rt) computes the checksum of the nine bytes
of `Wikipedia` and returns 42 if it equals `0x11e60398`.

```powershell
./rattle/windows-arm64/Stage0.ps1 ./rattle/windows-arm64/examples/aggregate.rt -Backend LLVM -Run
./rattle/windows-arm64/Stage0.ps1 ./rattle/windows-arm64/examples/adler32.rt -Backend LLVM -Run
./rattle/windows-arm64/stage0/TestLLVM.ps1
```

[LLVM.antt](stage0/src/LLVM.antt) selects typed operations from the same
reference MIR used by the direct backend. The [emitter](stage0/llvm.rs)
reads those operations, resolves type terms and function signatures, and
writes LLVM IR. In a checkout the driver builds the emitter on demand with
Rust. The portable kit includes a native ARM64 emitter. Clang and LLD link
the IR for `aarch64-w64-windows-gnu` with a console entry point and
`ExitProcess` for faults. Set `-Optimization` from 0 to 3 (default 2).

Inspect `build/stage0/llvm/aggregate/` for the MIR, `selection.txt`,
`program.ll` and `aggregate.exe`. Use `-MirOnly` to stop before LLVM
emission. Omit `-Run` to build without executing the program.

The subset includes signed and unsigned 8, 16, 32, 64 and 128-bit integers,
pointer-sized integers, booleans, bit operations, shifts, division,
remainder, integer casts, direct calls and recursion, branches, blocks
and loops. It supports fixed and repeated arrays, tuples, structs,
enum constructors and matches, stack storage, references and raw pointer
loads and stores. The [LLVM core](stage0/core.rt) provides `Option`,
`Result`, shared and mutable slices, splitting, filling, copying and byte
operations. `copy_from_slice` requires equal lengths and copyable elements.
Slice indexing uses the bounds checks emitted by the reference front end.
Checked slicing supports `a[..end]`, `a[start..]` and `a[start..end]`.
For shared slices, `get` accepts those ranges and `split_at_checked`
accepts a split point. Both return `None` for invalid bounds.
Outside `-StreamOnly`, [`get`](stage0/slice_get.rt) also accepts a single
`usize` index and returns `Option<&T>`. The core
also supports slice searches with `iter().position(...)`, byte-slice
equality and `strip_prefix`, wrapping arithmetic, `usize::checked_add`
`u32::saturating_mul` and `u64::from_le_bytes`. These operations support the upstream
[compiler file-header test](Bootstrap.md#native-compiler-file-headers).
The LLVM emitter handles leading and trailing zero counts, strict `i32` to `f32`
conversion for magnitudes up to 2²⁴ and `f32::to_bits`. Other floating-point
operations remain unsupported.

[Static data](stage0/statics.rs) can contain scalar values, arrays,
repeats, aggregates and pointers to other statics. The emitter validates
initializer types and resolves pointer targets after collecting the
module. It limits each expanded nonzero repeat to 64 MiB of LLVM text.
Tuples with the same field types share a layout, including tuples
returned by functions and stored in tables.

[Generic specialization](stage0/instances.rs) resolves known MIR type
and const arguments. It emits one function or aggregate per distinct
application. The compiler reserves the instance ID before following calls
so that recursion can reuse the same instance. A limit of 4,096 instances
bounds specialization. A known method combines the implementation's
arguments with the ones supplied at the call site. For example, the
compiler calls `Id<K>::hash<H>` with a specific table key and hasher.
When a generic comparison requires `PartialEq` through an `Eq` bound,
the emitter reads the corresponding part of the concrete implementation.
It defers the dependent definition until that implementation is available.
This also handles vector indexing, destructors and the captured closures
that initialize the decoder tables. The emitter
interns full decimal MIR IDs because closure IDs can exceed 64 bits.
The minimal core supports `Clone::clone`, including a fallback for
copyable values. Dynamic dispatch, general trait witnesses,
custom representations, general foreign calls and the full standard
library remain unsupported.

Multi-variant enums use a private 32-bit variant index followed by slots
for every payload. This layout can differ from Rattle's native layout.
Avoid observing enum size, alignment or bytes, including through enclosing
aggregates or raw memory operations. Keep these values inside generated
code. The optional Windows runtime exposes only scalar and pointer arguments.

`core::ptr::copy_bytes` supports overlapping buffers. The caller must
guarantee disjoint regions for `core::ptr::copy_nonoverlapping`.
`core::ptr::fill_bytes` writes a repeated byte. Counts are in bytes.
All three operations are unsafe. The backend uses LLVM memory intrinsics,
[freestanding helpers](stage0/memory.c) and LLVM MinGW compiler builtins
for larger stack frames.

**Trust boundary.** Use trusted, well-defined programs. LLVM builds skip
the ARM64 model and have no execution fuel limit. The emitter checks
strict integer overflow, invalid shifts, division faults, lossy plain
casts, null dereferences and array bounds. A failed runtime check exits
with 256. With `-Run`, the driver reports the fault before replacing
any previous executable. These checks do not ensure pointer validity,
prove MIR preservation or verify the LLVM optimizer. The separate
[zlib compiler](zlib/LLVM.ps1) still handles the multi-module codecs.

### Upstream Huffman encoding and decoding

From the repository root, run

```powershell
./rattle/windows-arm64/stage0/TestCodes.ps1
```

The test copies [codes.rt](../examples/zlib/blocks/src/codes.rt),
[code.rt](../examples/zlib/common/src/code.rt),
[bits.rt](../examples/zlib/common/src/bits.rt) and
[tables.rt](../examples/zlib/common/src/tables.rt) unchanged into temporary
crates. A [small bytes library](stage0/huffman/bytes/lib.rt) provides
copy, load and store operations in place of the SIMD library.

The [alphabet driver](stage0/huffman/main.rt) reads 288 code lengths.
For each complete tree it builds the upstream decoder and checks all
32,768 possible 15-bit prefixes against the encoder's codes. PowerShell
independently computes every code by traversing the code space. The 15
alphabets include the fixed DEFLATE tree, a depth-15 tree, sparse and
generated trees, incomplete and oversubscribed trees and invalid lengths.
The driver also checks every length from 3 to 258 and every distance
from 1 to 32,768 against the range represented by its symbol.

The [fixed-block driver](stage0/huffman/fixed/main.rt) uses the upstream
bit reader, code lookup and length and distance tables to decode one
final raw DEFLATE block with fixed codes. It expects one pipe write up
to 1,024 bytes and permits up to 4,096 output bytes. Tests include
overlapping matches, extra length and distance bits, truncated input,
reserved codes and invalid distances.

Both drivers run at `-O0` and `-O2`. The script defaults to a 3 GiB AnTT
memory limit and prints both output directories. Rebuild AnTT if an older
Windows checker stops at a 64 MiB heap. These tests exercise native code
without verifying the source contracts or the generated instructions.

### Raw DEFLATE through reference MIR

Run these commands from the repository root with PowerShell 7.4 or newer.

```powershell
./rattle/windows-arm64/stage0/Inflate.ps1
./rattle/windows-arm64/stage0/TestInflate.ps1
```

[Inflate.ps1](stage0/Inflate.ps1) compiles all five files of the original
[inflate crate](../examples/zlib/inflate/src) unchanged. It uses the original
`bits.rt`, `code.rt`, `output.rt`, `tables.rt` and `target.rt` from common. A [small
crate root](stage0/huffman/common/lib.rt) supplies the error enum and
stored-block reader, and [bytes](stage0/huffman/bytes/lib.rt) supplies
scalar byte operations. The default AnTT memory limit is 4 GiB.

The [filter](stage0/huffman/inflater/main.rt) builds as
`rattle/windows-arm64/build/stage0/inflater/inflater.exe`. It reads one
raw DEFLATE stream from stdin through EOF and writes the output only on
success. Stored, fixed and dynamic blocks can occur in the same stream.
The filter accepts at most 8,192 compressed bytes and 32,768 decoded bytes.
Exit code 1 means invalid or trailing data, 2 means insufficient output
space and 3 means oversized input. For zlib streams, see the
[framed filters](#zlib-through-reference-mir) below.

The Windows runtime provides growable `Vec<T>` storage for copyable
values with `vec![value; length]`, `new`, `with_capacity`, `push`,
`extend_from_slice`, `truncate`, indexing, `len`, `as_slice` and
`as_mut_slice`. `extend_zeroed` appends zeroes for copyable elements
that implement the unsafe `std::vec::Zeroable` marker. The table builder copies entries between disjoint slices
of the same allocation. `Option::get_or_insert_with` supports the shared
closures used here. The vectors release their Windows heap buffers on drop.

[TestInflate.ps1](stage0/TestInflate.ps1) tests the generated code at
`-O0` and `-O2` with .NET DeflateStream data, cross-block references,
reused dynamic tables, malformed data and input and output limits.
The unoptimized build counts live allocations on success and error paths.
These are native execution tests. The LLVM path does not verify the
source contracts or check the generated code against the ARM64 model.

### Zlib through reference MIR

Run from the repository root in PowerShell 7.4 or newer. The first command
builds both filters. The test command rebuilds them in a fresh directory.

```powershell
./rattle/windows-arm64/stage0/Zlib.ps1
$dir = './rattle/windows-arm64/build/stage0/zlib'
'hello' | & "$dir/compress/compress.exe" 7 | & "$dir/decompress/decompress.exe"
./rattle/windows-arm64/stage0/TestZlib.ps1
```

[Zlib.ps1](stage0/Zlib.ps1) compiles the original [zip crate](../examples/zlib/zip/src/lib.rt)
unchanged with the reference front end, LLVM backend and Windows runtime.
Both filters use the same [codec](stage0/zlib/codec/lib.rt). Each
entry point gets a separate AnTT evaluation with its own implementation
and a [declaration](stage0/zlib/interfaces) for the other direction.
This lets the reference front end type-check both public functions of
`zip` within the Windows judge's 2 GiB heap ceiling. The LLVM emitter
starts at `main` and follows direct calls and resolved method calls.
A reachable call to an unbound declaration fails the build.

The default AnTT value limit is 4 GiB. If an older checker stops at
1,025 MiB, rebuild AnTT. The process also needs memory for the checker
tables and other arenas. Inspect each filter's directory for its MIR,
selected operations, LLVM IR and executable.

The compressor accepts one optional decimal level from 0 to 10. Omitting
the argument selects level 4. A single executable supports every level.
It compiles the original lean-zip [deflate](../third_party/lean-zip/lean_deflate/src),
[blocks](../third_party/lean-zip/lean_blocks/src), [matches](../third_party/lean-zip/lean_matches/src)
and [optimal parser](../third_party/lean-zip/lean_optimal/src) crates unchanged.

| Level | Encoder behavior |
| --- | --- |
| 0 | Store without compression |
| 1–2 | Direct or shallow greedy matching |
| 3–5 | Greedy or lazy matching, with profile selection from 1 MiB |
| 6, 8 | Lazy matching with different search depths and optional block splitting |
| 7 | Select search effort and block splitting from the input profile |
| 9–10 | Compare a lazy parse with an optimal parse. Level 10 refines the symbol costs |

The planner can split blocks when the token distribution changes.
For inputs of at least 1 MiB, the encoder samples four regions and can
choose stored blocks immediately for high-entropy data.

- Decompression uses the same upstream inflate crate as the raw filter.
  It retries with twice the output space on `TooSmall`, starting at 64 KiB.
  The zip crate checks the header, rejects preset dictionaries and requires
  exactly the four Adler-32 trailer bytes after the last block.
- Both use the [portable Rattle body of adler2](stage0/zlib/checksum/lib.rt)
  without the x86 assembly declaration. They buffer a single stream through
  EOF and write binary stdout only after success.

| Filter | Maximum input | Maximum output |
| --- | ---: | ---: |
| `compress.exe` | 4 MiB | 4,194,635 bytes |
| `decompress.exe` | 4,194,635 bytes | 16 MiB |

Exit codes are 0 for success, 1 for invalid or trailing data, 2 for output
overflow, 3 for input overflow and 4 for invalid compressor arguments.
The input bound includes zlib framing
and enough room for stored blocks on 4 MiB of data.

[TestZlib.ps1](stage0/TestZlib.ps1) checks both directions against .NET
`ZLibStream`, tests all levels, adaptive splits, invalid arguments,
malformed streams and size limits, and checks that
`-O0` and `-O2` emit identical bytes. The unoptimized builds also count
live heap allocations. These tests run native programs. The linked ARM64
proofs for [the separate codec driver](zlib/LLVM.ps1) do not cover them.

To compare encoded sizes with the fixed-code build, use a local copy of
the Canterbury corpus. [Prepare.ps1](zlib/Prepare.ps1) can populate
`rattle/windows-arm64/zlib/build/canterbury` with `-Corpus canterbury`.

```powershell
./rattle/windows-arm64/stage0/TestZlib.ps1 -CanterburyDirectory ./rattle/windows-arm64/zlib/build/canterbury
```

The test checks the 11 files against the repository's SHA-256 manifest,
requires dynamic blocks on these inputs and writes `canterbury.csv` in
the printed build directory. The same 2,810,784 input bytes compressed
to 988,672 bytes with the fixed-code build (`294958e71`) and 782,678
bytes at level 4 with the upstream planner, a 20.8% reduction in compressed
size. At level 10 the same files compressed to 680,219 bytes. All 121
file and level combinations matched the separate `lean_compress.exe`
byte for byte and decoded with both the stage 0 filter and .NET.

### Windows command-line programs

The [argument example](examples/arguments.rt) follows the bootstrap CLI.
It calls `std::env::try_args()`, skips the executable name and collects
the remaining arguments into a `Vec<String>`. It writes each argument as
UTF-8 followed by a zero byte. It exits with 42 for no user arguments,
1 for conversion failure and 0 after writing the words.

```powershell
./rattle/windows-arm64/Stage0.ps1 ./rattle/windows-arm64/examples/arguments.rt -Backend LLVM -Runtime
./rattle/windows-arm64/stage0/TestArguments.ps1
```

The [CLI library](stage0/std/cli.rt) supplies owned UTF-8 strings with
`new`, `from`, `push_str`, `as_str` and `as_bytes`. The argument iterator
implements `next`, `skip` and `collect` for this use. The Windows adapter
decodes quotes and backslashes from `GetCommandLineW` and rejects invalid
UTF-16. The reference driver recognizes the runtime's `ExitCode` type
by its resolved identity. The LLVM emitter checks the single-byte layout
and returns that byte as the process exit status.

Use `-Runtime -StreamOnly` to omit the CLI library for large stream
filters. This also omits [compiler integer support](stage0/compiler_integers.rt)
for derived equality, defaults, signed maxima and `u32::saturating_mul`.
[Zlib.ps1](stage0/Zlib.ps1) does this to keep the compressor
within AnTT's evaluation limits. The stream runtime retains `decimal_arg`.

### Compiler data structures

The full runtime supports [ordering, hashing and iteration](stage0/compiler_traits.rt)
for the [compiler base tests](stage0/TestBase.ps1). The tests exercise
`PhantomData`, the erased `Owns` marker, `Ord` for strings and selected
unsigned integers, and `for` over half-open `usize` ranges and shared
slices. The `Hash` implementations for `u32` and `u64` write little-endian
bytes to the supplied `Hasher`.

The [index test](stage0/bootstrap/index.rt) exercises the compiler's
`ItemIndex`, `FixedIndex` and `Occurrences`. The full runtime supports
`usize::saturating_mul` and `usize::checked_next_power_of_two` for
capacity calculations. Its `TryFrom` implementation converts `usize`
to `u32` and returns a unit-like `TryFromIntError` on overflow.
`Option<T>` supports `filter` and is copyable when `T` is copyable.
`Option<&T>::copied` copies a present referent.

The [source file test](stage0/bootstrap/source.rt) uses byte ranges on
UTF-8 strings. The full runtime accepts `start..end`, `..end` and
`start..`. The `get` method returns `None` if a range is reversed,
exceeds the string length or splits a character. Indexing the same
invalid range exits with status 256. The compiler counts lines and
columns with lazy `filter`, `rev`, `take_while` and `count` operations.
Reverse iteration supports shared slices and half-open `usize` ranges.

The [key filter test](stage0/bootstrap/filter.rt) builds a vector of
atomic words with `map` and `collect`. The full runtime provides
`FromIterator` for `Vec<T>` and by-value iteration over arrays with
copyable elements. The `all` method stops at the first failed predicate
and leaves subsequent items available. Cloning the filter shares the
atomic words through `Option<Arc<Vec<AtomicU64>>>`.

The [claims test](stage0/bootstrap/claims.rt) links the full upstream
`compiler/base` crate using the staged driver. Item paths use `fold`
for hashing and `enumerate` with `Display::fmt` for formatting. The
log uses `split_first_chunk` to read fixed-size headers and `div_ceil`
to count packed words. Dropping a `Result` releases any owned payload,
including a second log rejected by `SetOnce`.

The [stack test](stage0/TestStack.ps1) runs the full compiler stack
crate. Its frames use [ownership operations](stage0/compiler_collections.rt)
including `Option::take`, `Option::replace` and `mem::replace`. Empty
vectors can release their allocation without a `Drop` bound on elements.

The [encoding test](stage0/TestEncoding.ps1) builds the complete
`compiler/encoding` crate with `-Runtime -Collections -Staged`. The optional
[collections module](stage0/std/collections.rt) adds owning vector
iteration, heapsort, stable sorting by key and an open-addressed hash map.
The map supports insertion through `entry().or_default()`, lookup and
iteration. Its deterministic hash is intended for trusted compiler inputs.
The LLVM backend can take the address of a named function, including a
generic instance, and call it through a function pointer. The reference
front end supplies the typed MIR and the adapters for callable traits.

The [diagnostics test](stage0/bootstrap/reports.rt) stores owned messages
in `Vec<(Span, String)>` and checks equality and debug formatting. The
full runtime can clone vectors of cloneable elements. Truncation, clearing
and destruction drop only initialized elements. Moving a vector's contents
to a larger buffer transfers ownership without dropping them. The stream
runtime keeps its simpler cleanup for copyable elements.

The [allocation hook](stage0/std/cli.rt) follows the reference front
end's [promotion rules](../reference/src/Elaboration/Expressions.antt).
For example, `SmallVec<T>::as_slice` can borrow an empty array in a
generic function. Zero-sized promotions use an aligned static address.
Each nonzero promotion reserves storage for the lifetime of the process.

### Shared ownership and atomics

The full LLVM runtime includes [`std::sync::Arc<T>`](stage0/std/sync.rt)
for strong references to sized values. Cloning shares one allocation.
Use `Arc::ptr_eq` for identity, `Arc::strong_count` for a snapshot of the
count and `Arc::get_mut` for exclusive access with one owner.
`Arc::try_unwrap` returns the handle on failure. `Arc::into_inner`
consumes the handle even if other owners remain. Weak references and
dynamically sized targets remain unsupported.

The full LLVM runtime provides [`core::sync::SetOnce<T>`](stage0/compiler_sync.rt)
and [`std::sync::KeyedOnce<K, T>`](stage0/std/sync.rt). Both offer
`new`, `get` and `set`. A successful `set` returns `Ok(())` for the
unkeyed cell and a reference to the published value for the keyed cell.
The key takes no runtime storage. A strong compare-exchange reserves the
empty cell. The winner writes its value and publishes it with a release
store. Losing calls to `set` return their value in `Err`. An acquire load in
`get` returns `None` until publication finishes. Shared access requires
the stored type to be both `Send` and `Sync`.

`std::sync::atomic::{AtomicU64, AtomicUsize}` supports `new`, `load`,
`store`, `fetch_add` and `fetch_or`. Both updates return the old value.
The OR operation retries a compare-exchange if another thread changed
the word. As in upstream Rattle, reads acquire and writes release even
for `Relaxed`. `SeqCst` requests sequential consistency.

The LLVM backend lowers integer atomic loads, stores, wrapping fetch-add and compare-exchange
for 8, 16, 32 and 64 bits. `std::intrinsics` exposes the acquire/release
operations and their `_seq_cst` variants. Compare-exchange returns the
observed value. The caller must supply a live, naturally aligned address
and respect the atomic access rules. The emitter checks null and alignment.

The [memoization tests](Bootstrap.md#compiler-memoization) use native
Windows threads supplied by a C harness. The runtime has no Rattle thread
launcher yet. The ARM64 model does not verify these concurrent executions.

### Compiler diagnostics

The full LLVM runtime includes [`format!`](stage0/std/fmt.rt) for plain
display of strings, signed and unsigned decimal integers through 64 bits,
and I/O errors. The reference macro expander handles captured names,
positional arguments and escaped braces. The formatter also accepts
`write!` to append text to a `Formatter`. Plain `{:?}` supports borrowed
strings with ASCII escapes, integers through 64 bits and derived
`Debug` for structs and enums whose fields
implement it. Width, precision, radix and pretty printing remain unsupported.

```rust
use std::io::{self, Write};

fn note(path: &str) -> io::Result<()> {
    io::stderr().write_all(format!("reading {path}\n").as_bytes())
}
```

Redirected stderr receives the original bytes. Console writes convert
UTF-8 to UTF-16 without changing the console code page. A failed write
returns an I/O error. [TestDiagnostics.ps1](stage0/TestDiagnostics.ps1)
checks the [compiler's reporting functions](Bootstrap.md#reporting-compiler-errors).

### Windows file access

With `-Backend LLVM -Runtime`, [std::fs](stage0/std/fs.rt) supplies
`read`, `read_to_string` and `write`. Binary reads preserve every byte.
Text reads reject invalid UTF-8. File names are UTF-8 strings converted
to UTF-16 for `CreateFileW`. Embedded NULs are rejected.

`File::open` opens for reading, `File::create` truncates an existing file,
and `File::create_new` fails if the name exists. Import `std::io::Read`
for `read_to_end` and `std::io::Write` for `write_all`. Files close on
drop. Use `file.close()` to check the close result. I/O errors expose
the Windows error number through `raw_os_error()` and a category through
`kind()`. Use `OpenOptions` to combine read and write access with
`create`, `truncate` or `create_new`. Exclusive creation takes precedence.

`fs::metadata(path)` and `file.metadata()` report length and whether a
path is a file or directory. Import `std::io::{Seek, SeekFrom}` to seek
from the start, current position or end. Windows file positions range
from zero through 2⁶³ − 1. `file.read_exact_at(&mut bytes, offset)`
uses a separate handle so the original position stays unchanged even
on `UnexpectedEof`. `fs::rename` can replace a file on the same volume.
`fs::remove_file` deletes a file. Run
`./rattle/windows-arm64/stage0/TestDisk.ps1` to exercise these operations
with [compiler disk functions](Bootstrap.md#reading-compiler-files-by-offset).

Pass paths to a runtime program with `-Run -ArgumentList 'in.rt','out.bin'`.
Relative paths start in the caller's PowerShell directory. Run
`./rattle/windows-arm64/stage0/TestFiles.ps1` from the repository root
for the [compiler file example](Bootstrap.md#reading-and-writing-compiler-files).
The LLVM programs run with the caller's file permissions. Use trusted
source and paths. The ARM64 model does not check filesystem calls.

### Windows runtime and streaming zlib

Compile the [store program](examples/store/main.rt) and its
[checksum library](examples/checksum/adler.rt) from the repository root.
Use PowerShell 7.4 or newer for binary pipelines.

```powershell
Set-Location rattle/windows-arm64
./Stage0.ps1 examples/store -Library examples/checksum -Backend LLVM -Runtime
'hello' | ./build/stage0/runtime/store/store.exe > ./build/hello.zlib
./stage0/TestRuntime.ps1
```

The example reads up to 32 KiB at a time into one heap allocation.
[blocks.rt](examples/store/blocks.rt) writes a zlib header, stored DEFLATE
blocks, a final empty block and the big-endian Adler-32 checksum. This
format preserves the input without reducing its size. Use the existing
`zlib/LLVM.ps1` filters for compression with level selection. After
building those filters, run the following commands to compare the
streams against the Rattle decoder and check the small sample in AnTT.

```powershell
./stage0/TestRuntime.ps1 -WithCodec
./zlib/Verify.ps1 -StreamPath ./build/hello.zlib
```

`-Runtime` requires `-Backend LLVM` and the Windows target. It builds
[the stage 0 std crate](stage0/std/lib.rt) with the upstream
[OS intrinsics](../library/os/src/intrinsics.rt). It binds resolved
function IDs to a [freestanding C adapter](stage0/runtime.c) linked with
Kernel32. Application declarations cannot add or replace these imports.
`-MirOnly` stops before compiling the adapter. Run the generated executable
directly when redirecting binary streams. With `-Run` the process inherits
the driver's handles.

| Function | Contract |
|---|---|
| `std::heap::allocate(bytes)` | Returns a zeroed allocation from the process heap. Allocation failure exits with 257. |
| `std::heap::at(buffer, index)` | Computes a byte pointer using the address intrinsics. The caller must check bounds before dereferencing. |
| `std::heap::release(buffer)` | Pass the original allocation once. Returns 1 on success and 0 on failure. |
| `std::env::decimal_arg(fallback)` | Reads one optional unsigned decimal argument. Returns the fallback if omitted and `u32::MAX` for invalid input. No signs, leading zeros or extra arguments. |
| `std::env::try_args()` | Full runtime only. Includes the program name. Returns `Err` if the command line cannot be converted to UTF-8. |
| `std::io::read(buffer, capacity)` | Reads up to capacity bytes from stdin. Returns the byte count, or zero at EOF or for zero capacity. Errors exit with 258. |
| `std::io::write(buffer, length)` | Writes all bytes to stdout and returns length. Errors exit with 259. |
| `std::io::stderr().write_all(bytes)` | Full runtime only. Returns `io::Result<()>`. Requires `std::io::Write` in scope. |

Callers must provide live buffers covering the requested ranges, writable
for reads from stdin. The runtime has no automatic cleanup for individual
allocations. The model does not check these Kernel32 calls or the LLVM
code. The stream check only certifies the decoded bytes for its input.

## Functions, branches, loops and output

[count.rt](examples/count.rt) adds 1 through 6 in a loop, calls a helper on each
iteration, selects a message and returns 42. Run the linked program directly
to see its stdout and exit status.

```powershell
& ./rattle/windows-arm64/build/count/count.exe
$LASTEXITCODE
```

The driver selects the [Rust front end](frontend/main.rs) when it sees control
flow, extra functions or printing. In a source checkout it builds the front
end with the installed ARM64 Rust toolchain on first use. Pass `-ControlFlow` to use this path for
an arithmetic-only file too.

- Each function returns `u8` and takes zero, one or two named `u8` parameters.
  Functions can be declared in either order. The entry is `fn main() -> u8`.
  Calls evaluate their arguments left to right. Recursion is bounded.
- Use `let x: u8 = ...;` or `let mut x: u8 = ...;`. Mutable bindings allow
  `=`, `+=`, `-=` and `*=`. Arithmetic supports decimal bytes, parentheses,
  `+`, `-` and `*`. An out-of-range intermediate on the evaluated path fails the build.
- Use `if`, `else` and `while` with two expressions compared by `==`, `!=`,
  `<`, `<=`, `>` or `>=`. A function can end in a value or a complete
  `if/else` with a value in each arm. Early `return expression;` is supported.
- `print!("text");` and `println!("text");` write literal UTF-8 bytes.
  Newline, tab, carriage return, quote and backslash escapes are supported.
  No format arguments, arbitrary FFI or input are available. The parser accepts
  `#[unconfined]` without checking Rattle's effect rules.

The compiler accepts up to 1,024 tokens and 512 program instructions.
Each function saves FP and LR in a 64-byte frame and has 12 aligned word slots
for parameters, locals and temporaries. The evaluator bounds calls to depth 32,
evaluation to 4,096 steps, and output to 128 events of at most 255 bytes each.
The model has a separate limit of 2,048 steps. A comparison and its conditional
branch count as one step. Build success requires both bounds to hold.

### What the control-flow check covers

The front end evaluates the closed program and separately lowers it to
[assembly and AnTT encoder expressions](frontend/backend.rs). After linking,
the driver reads the program words from the PE entry point. The generated
certificate checks equality with the AnTT encoding and then checks the
[machine model](control/src/Lib.antt) against the reference evaluator's
expected exit status and ordered output IDs for arbitrary initial W0 and W1.
Only a passing candidate is
promoted to the named executable. The model tracks relative PC, LR, stack frames,
initialized slots, W0 and W1. It checks the executed path of this program.

The certificate trusts the [Windows output adapter](frontend/write.s). Its instructions,
message data, import thunks and Windows itself are outside the certificate.
The model assumes each adapter call writes the requested message. The adapter
uses `GetStdHandle` and `WriteFile`, and calls `ExitProcess(256)` on failure
or a short write. With `-Run` the driver captures stdout and compares the raw
bytes and exit status with the reference result. The test suite also checks
the imports and deliberately corrupts two certificate claims.

The separate [ARM64 model](../../arm64-model/README.md#windows-user-processes)
can execute the linked examples including the adapter and import thunks
under modeled Windows calls. Its [MIR proofs](../../arm64-model/README.md#rattle-mir-proofs)
relate strict byte arithmetic and unsigned branch conditions to Rattle's
operator semantics under a fixed two-register assignment.

## Arithmetic-only path

The original PowerShell parser handles one function, `fn main() -> u8`, zero or more immutable
`let name: u8 = expression;` bindings, and a final expression. Supported
expressions are decimal byte literals, previous bindings, parentheses, addition,
subtraction and multiplication. Multiplication binds more tightly. Operators
at the same precedence associate to the left. Line comments begin with `//`.

The parser substitutes bindings before code generation. It rejects arithmetic
outside 0–255, more than 48 binary operations after expansion, and expressions
that require over four simultaneous stack slots. There are no calls, loops,
pointers, imports, contracts, input or output other than the exit status.
The parser does not perform general Rattle syntax, type or borrow checking.

### What the arithmetic check covers

[Lib.antt](model/src/Lib.antt) defines the expression evaluator, encoder,
decoder and a small operational semantics for an A64 leaf function. The model
maintains a PC offset, SP, W0, W1 and byte-addressed stack memory. The initial
SP is represented by 65536. The frame occupies the 16 bytes below it. Only
aligned 32-bit loads and stores in that frame are supported. Loads require all
four bytes to have been written. Arithmetic wraps at 32 bits. The instruction
stream is an immutable little-endian integer with the first word in its low
32 bits. Fetch advances sequentially. There is no branch except return through
the unchanged link register.

| Instruction form | Effect |
|---|---|
| `sub sp, sp, #16` | Allocate the frame at entry |
| `movz w0, #imm16` | Load a constant |
| `str w0, [sp, #offset]` | Spill the left operand |
| `ldr w1, [sp, #offset]` | Reload the left operand |
| `add`, `sub`, `mul w0, w1, w0` | Compute a 32-bit result |
| `add sp, sp, #16` | Restore the stack pointer |
| `ret` | Return W0 with the original SP |

Each build generates closed equalities for the expanded expression. They check
that it fits the byte and frame bounds, evaluates to the expected value, and
that executing the encoded instructions in the model returns that value
for any incoming W0 and W1. A separate equality checks the exact packed
integer printed by AnTT against the encoder definition.
The `mir_value` equality uses the [expression theorem](../../arm64-model/arm64-mir/src/Expressions.antt)
to check that Rattle's strict `u8` operators give the same value.
The generated project imports the language semantics, enabling AnTT's
`nat`, `char` and `string` extensions. This starts at the expanded expression
tree and assumes the parser and binding substitution produced that tree correctly.
The driver checks the PE32+ machine type, entry point and every byte of the
linked `.text` section. With `-Run` it compares the observed Windows exit code
against the expected value.

The proof covers this expression in this model. Trust still includes the parser,
the native AnTT port and its kernel, the instruction definitions, the PE inspection
code, the Windows loader and entry convention, and the hardware. This does not
establish a general compiler theorem, model Windows services, or cover exceptions,
page tables, concurrency, weak memory ordering or the full Arm instruction set.
The [Windows ARM64 ABI](https://learn.microsoft.com/en-us/cpp/build/arm64-windows-abi-conventions)
and [PE specification](https://learn.microsoft.com/en-us/windows/win32/debug/pe-format)
describe the platform conventions.

## AnTT host limitations

The Windows port uses `VirtualAlloc` and `VirtualFree`. The evaluator sizes
its growing arenas with a 32 GiB address-space estimate on 64-bit Windows
and 1 GiB on 32-bit Windows. The 64-bit judge starts small and can retry
with a heap of up to 2 GiB per task. The AnTT value limit, the shared
machine budget and available Windows commit still apply. The evaluator
keeps committed pages until the corresponding allocation is dropped.
Use one worker and `--no-cache` for this experiment. The Unix process
accounting, abort hook and inode tracking have no
equivalent guarantees here. The upstream Linux-only integration tests and full
Rattle bootstrap are outside this experiment.

The judge test `objects_past_32_bits_are_told_from_those_below` allocates a
heap of 2³³ eight-byte cells plus other tables. Windows charges the full commit
for those 64 GiB up front. That test fails at allocation on the 16 GB test host.
