# Compile Rattle programs on Windows ARM64

Extract the entire zip. Open PowerShell 7.4 or newer in the extracted folder.
To compile the scalar example, run the following commands. The packaged
Rattle backend runs with PowerShell and the bundled AnTT executable.
It needs no installed Rust, assembler or linker.

```powershell
Set-Location rattle/windows-arm64
./CompileArm64.ps1 examples/stage0.rt -Run
./CompileArm64.ps1 examples/loop.rmi -Run
```

If the kit includes `tools/rattle-compile.exe`, these commands use the
native Rattle front end as well as the Rattle backend.

```powershell
./CompileArm64.ps1 examples/stage0.rt -Compiler ./tools/rattle-compile.exe -Run
./stage0/TestNativeCompiler.ps1
```

The native front end takes one trusted UTF-8 file with
`#![targets("aarch64-windows")]` and ordinary functions over bytes and
booleans. Use `fn main() -> u8` as the entry point. The compiler parses,
resolves names, checks types and borrows, and lowers the bodies to
packed MIR. The backend writes a Rattle object and links a Windows
executable. The `Mir`, `Object` and `Executable` fields give the paths.
AnTT runs the resulting image before publication. This path uses
unproved admission and has no macro expansion or library loading.
This single-file compiler cannot build itself.

Both example files call an addition function in a loop and return 42.
Without `-Compiler`, the first command uses the AnTT reference front
end for Rattle source. The second starts with a closed
program of packed compiler MIR functions. For that input the Rattle
backend selects instructions itself. Only the executable model needs
AnTT. The packed file is a Windows test format for trusted programs. The
reference front end selects instructions from typed MIR. The native
Rattle backend encodes them and writes Windows unwind records to a
single Rattle object. Its link step turns the object into an executable. AnTT evaluates that image before the driver publishes
it. The returned `Object` and `Executable` paths identify both outputs.
This path supports the Direct subset described below. The backend
itself was built with Stage 0 and LLVM.

The kit also includes the compiler's native syntax parser. Run it in the
same directory, with one or more UTF-8 input files. It checks items and
function bodies. It skips macro expansion, name resolution and type
checking. Success is silent. Syntax errors return 1, and missing input or
unreadable files return 2.

```powershell
./tools/rattle-parse.exe examples/stage0.rt
./stage0/TestParser.ps1
```

For the other builds below, start again in the extracted folder.
Use native ARM64 LLVM MinGW on PATH, including clang, llvm-nm and llvm-readobj.
The linked-code proofs currently target the output of LLVM MinGW 20261117
(Clang 23.1.6) with -mcpu=native on Snapdragon X. Different code generation
can cause AnTT checks to fail even when the programs run.

```powershell
Set-Location rattle/windows-arm64
./Build.ps1 -Source examples/count.rt -Run
./Stage0.ps1 -Source examples/stage0.rt -Run
./Stage0.ps1 -Source examples/aggregate.rt -Backend LLVM -Run
./stage0/TestArguments.ps1
./stage0/TestFiles.ps1
./stage0/TestDisk.ps1
./stage0/TestDiagnostics.ps1
./stage0/TestMemo.ps1
./stage0/TestArc.ps1
./stage0/TestStageCache.ps1 -Grouped
./stage0/TestSourceText.ps1
./stage0/TestPackedMir.ps1 -BatchesPerCheck 4 -StageCache ./build/cache
./stage0/TestLimits.ps1
./stage0/TestBase.ps1
./stage0/TestEncoding.ps1
./stage0/TestStack.ps1
./stage0/TestWalk.ps1
./stage0/TestMir.ps1
./stage0/TestPool.ps1
./stage0/TestTypeSupport.ps1 -StageCache ./build/cache
./stage0/TestTypeValues.ps1 -StageCache ./build/cache
./stage0/TestDriverFiles.ps1 -StageCache ./build/cache
./stage0/TestSyntax.ps1 -StageCache ./build/cache
./stage0/TestCliArguments.ps1 -StageCache ./build/cache
./stage0/TestParallel.ps1 -StageCache ./build/cache
./stage0/TestObject.ps1 -StageCache ./build/cache
./stage0/TestExecutable.ps1 -StageCache ./build/cache
./stage0/TestArm64Backend.ps1
./stage0/TestCodes.ps1
./stage0/Inflate.ps1
./stage0/TestInflate.ps1
./stage0/Zlib.ps1
'hello' | ./build/stage0/zlib/compress/compress.exe 7 | ./build/stage0/zlib/decompress/decompress.exe
./stage0/TestZlib.ps1
./zlib/LLVM.ps1 -Verify
./zlib/Test.ps1 -LLVM
./Stage0.ps1 examples/store -Library examples/checksum -Backend LLVM -Runtime
'hello' | ./build/stage0/runtime/store/store.exe | ./build/llvm/decompress.exe
'hello' | ./build/llvm/compress.exe 6 | ./build/llvm/decompress.exe
```

The kit includes a Rattle parser and ARM64 backend built with Stage 0.
The other prebuilt front ends and the AnTT checker were built with Rust.
PowerShell loads the included source encoder with `Add-Type`. Using the
kit requires no Rust installation, Cargo, Git or symlink support. Edit the included sources and rerun the build commands.
The checked compiler handles small closed programs like count.rt.
The separate experimental LLVM compiler accepts the included zlib dialect
and assumes trusted, well-typed inputs. Verification checks selected ARM64
routines and tables and does not prove complete codec correctness.

`Stage0.ps1` runs Rattle's reference front end in AnTT. The example
returns 42 in the ARM64 model and on Windows. Use `-MirOnly` in place
of `-Run` to inspect the reference MIR without linking an executable.
The driver accepts one standalone file or a directory containing main.rt.
It supplies a minimal core with the Copy marker. The default Direct backend
handles strict byte arithmetic, comparisons,
conditionals, loops and direct calls. It checks a single execution of the
linked program. It does not check contracts or bootstrap the full compiler.
The default target is `aarch64-windows`. An explicit crate target list
must include it. For a Linux MIR comparison, use
`./Stage0.ps1 examples/answer.rt -Target x86_64-linux -MirOnly`.
The experimental `-Backend LLVM` path feeds typed reference MIR to the
packaged mir-llvm tool. The aggregate example updates a fixed array,
passes a struct by mutable reference and returns 42 on Windows. Inspect
`build/stage0/llvm/aggregate/program.ll` for the generated IR. Use
`-Optimization 0` to disable optimization. The default is 2. This backend
runs native code without an ARM64 model check, borrow checking or a fuel
limit. Only run trusted, well-defined programs. A runtime check failure
returns 256 and causes `-Run` to fail.

LLVM builds include a small core with slices, Option, Result and byte memory
operations. The backend supports tuples and static lookup tables.
`./stage0/TestCodes.ps1` compiles the original zlib modules `codes.rt`,
`code.rt`, `bits.rt` and `tables.rt` with a small byte library. It checks
15 Huffman alphabets, every 15-bit prefix of each complete tree and
individual fixed DEFLATE blocks at two optimization levels. The test
sets a 3 GiB AnTT memory limit.

`./stage0/Inflate.ps1` compiles the original inflate crate via reference
MIR with a small common crate and scalar byte operations. The resulting
`build/stage0/inflater/inflater.exe` reads one raw DEFLATE stream from
stdin and writes the bytes to stdout. It handles stored, fixed and dynamic
blocks. The input limit is 8,192 bytes and the output limit is 32,768.
Exit codes 1, 2 and 3 indicate invalid or trailing data, output overflow
and input overflow respectively. Run `./stage0/TestInflate.ps1` to build
and test both optimization levels. The default AnTT limit is 4 GiB.
For zlib framing and Adler-32 checks, `./stage0/Zlib.ps1` builds two
native filters through reference MIR. The compressor accepts up to 4 MiB
and one optional level from 0 to 10, defaulting to 4. Level 0 stores
the input, level 7 selects a profile and levels 9 and 10 use optimal
parsing. Invalid arguments exit with code 4. The decoder accepts one
zlib stream up to 4,194,635 bytes and expands up to 16 MiB. Both filters
buffer through EOF and use the same data error codes as the raw inflater.
Only valid streams produce output.
`./stage0/TestZlib.ps1` checks both directions against .NET ZLibStream
at two optimization levels. The ARM64 proofs for the separate
`zlib/LLVM.ps1` driver do not cover these filters.

The LLVM backend uses a private enum layout. Avoid programs that depend
on the byte representation of enums or pass them across ABI boundaries.

Pass `-Library` one or more directories containing lib.rt, in dependency
order. A directory name is its crate name. Module paths follow filenames,
so `mod blocks;` resolves to blocks.rt in the same source tree.
`-Backend LLVM -Runtime` adds a small Windows std crate. It exposes the
process heap and binary standard input and output. Use valid buffers and
release each allocation once. The runtime also supplies growable
`Vec<T>` buffers for copyable values via `vec![value; length]`, `Vec::new`
and `Vec::with_capacity`. Use `push`, `extend_from_slice` and `truncate`. These
buffers release their storage on drop. The store example uses a 32 KiB heap buffer
and a separate checksum library to emit zlib streams with uncompressed
blocks. Run the generated executable directly in binary pipelines.

The [argument example](examples/arguments.rt) uses the same runtime for
`String`, `Vec<String>`, `std::env::try_args()` and `std::process::ExitCode`.
Run `./stage0/TestArguments.ps1` to check quoting, Unicode conversion,
exit status and allocation cleanup. The zlib filters select the smaller
`-StreamOnly` profile, which keeps the decimal level argument.

The full runtime includes `std::fs::read`, `read_to_string`, `write`
and `File`. Run `./stage0/TestFiles.ps1` for a native test that writes
and reopens a source file wrapped in the Rattle compiler's header format.
Run `./stage0/TestDisk.ps1` to compile selected functions from the bundled
compiler source and test metadata, seeks, positional reads, replacement
and deletion in a private build directory.
Run `./stage0/TestDiagnostics.ps1` for the compiler's exit codes, notes and
file errors. The full runtime supports `format!` with strings, decimal
integers and I/O errors. Import `std::io::Write` to use
`std::io::stderr().write_all(bytes)`.
Use `-Run -ArgumentList 'in.rt','out.bin'` to pass paths to your own
runtime program. These programs have the caller's file permissions.

Run `./stage0/TestMemo.ps1` to compile the bundled compiler memoization
library and test `std::sync::KeyedOnce` with 16 Windows threads. The C
test harness supplies the threads. The full runtime provides atomic loads,
stores, fetch-add and compare-exchange on integer words through 64 bits.
Run `./stage0/TestArc.ps1` to check shared compiler byte buffers and compare
the MIR and LLVM generated by one-shot and staged builds. With
`-Backend LLVM -Staged -MemoryGiB 4`, each library gets a separate AnTT
evaluation. The driver writes cumulative state to `src/Layer*.antt` in the
output directory and emits a single executable at the end.
Run `./stage0/TestLimits.ps1` to build the complete compiler limits crate
in stages and test the resulting ARM64 program at `-O0` and `-O2`. This
exercises derived equality, debug formatting and 128-bit constants.
Run `./stage0/TestBase.ps1` for the compiler's diagnostics, source files, spans,
typed tables, checked counts, small vectors, boxes, snapshots, names and bucket lookups.
The key filter test runs 16 Windows threads against shared atomic words.
The index test covers collisions, removal, resizing, full tables and repeated IDs.
The suite checks allocation balance at both optimization levels and tracks shared
owners across vector growth, truncation and reuse. The source test checks
UTF-8 snippets, line and column numbers and invalid ranges. The table test uses the
staged limits crate. The claims test builds the complete compiler base crate
in stages, checks path formatting and ID values, and reads back binary names.
It checks that only the two buffers owned by the global log remain live
after repeated initialization.

Run `./stage0/TestStack.ps1` to test the compiler stack, including 50,000
saved frames and allocation checks at `-O0` and `-O2`.

Run `./stage0/TestTypeSupport.ps1` for the runtime operations used by
type inference and traversal. It covers shared inference flags, unique
keys, slice searches, iterator pairs, checked arithmetic, copy-on-write
and UTF-8 paths. `TestTypeValues.ps1` runs the compiler's full name, head,
wide constant and level modules on Windows ARM64.

For larger experimental builds run the following command. You can also
change `types` to `expansion`, `traits`, `layout`, `foreign` or `field_order`.

```powershell
$options = @{
    StageCache = './build/cache'
    ModuleCache = './build/checker-cache'
    ArenaNodes = 28000000
    BatchesPerCheck = 8
}
./stage0/TestCompilerCrate.ps1 types @options
./stage0/TestCompilerCrate.ps1 lower @options
./stage0/TestCompilerCrate.ps1 borrowck @options
./stage0/TestCompilerCrate.ps1 resolve @options
./stage0/TestCompilerCrate.ps1 typeck @options
```

These tests compile the corresponding compiler libraries and use LLVM
MinGW for native execution. Run one at a time. Each evaluation gets an
8 GiB limit in addition to the driver's and checker's other memory.
Use `-MirOnly` to stop before code generation. Keep both caches in
trusted local directories. The stage cache holds compiler state and
translated fragments. The optional module cache lets AnTT trust
previously checked modules when translating more of the same snapshot.
Remove the `ModuleCache` setting to check the snapshot each time.

The `lower` test starts from a typed body for `20 + 22` constructed
with the compiler's own body writer. It runs the upstream lowering
pass, writes packed MIR and uses the bundled Rattle backend to produce
a standalone Windows program. The test compares the output from both
optimization levels and checks the executable in AnTT and on Windows.
This test does not parse or type-check source text. The separate
`borrowck` test checks a valid typed body and checks diagnostics
for reading an unassigned local and assigning an immutable local twice.

The `resolve` test compiles all 185 resolver files. It parses two
modules, checks imports and exports, and verifies errors for an unknown
type and a dependency with incompatible target support. Its declaration
groups preserve forward imports and can be restored independently.
The `typeck` test reuses that graph to check a valid function and a
return-type mismatch with the compiler's own body type checker.

Run `./stage0/TestElaborationSupport.ps1` for the heap, ordering,
range and vector operations used by elaboration. To build the source
compiler from the included libraries, use the same options as above
with a larger arena.

```powershell
$options.ArenaNodes = 48000000
$compiler = ./stage0/TestCompilerCrate.ps1 compile @options
./stage0/TestNativeCompiler.ps1 -Compiler $compiler.Executable
```

Run `./stage0/TestPool.ps1` for the calling-thread scheduler. It uses
the upstream agenda and ordered map with a Windows pool adapter.
The parallel test adds the sharded tables and reachability search.
The object test round-trips ARM64 bytes using the compiler's object
format. The executable test checks sparse output, replacement and
cleanup after a failed write.

`TestArm64Backend.ps1` compares machine code and unwind records with
Clang. `TestCliArguments.ps1` checks the option parser and diagnostics.
To rebuild the packaged backend from Rattle with LLVM and no
installed Rust toolchain, use the commands below.

```powershell
$backend = ./stage0/BuildArm64Backend.ps1 -StageCache ./build/cache
./CompileArm64.ps1 examples/stage0.rt -Emitter $backend.Executable -Run
```

Run `./stage0/TestMir.ps1` for the compiler's packed MIR, validation
and nested body traversal. It allows 8 GiB per checker stage. MIR, walk
and encoding tests accept `-StageCache ./build/cache` to reuse completed
libraries. Use a trusted local directory. Run one large build at a time.

Run `./stage0/TestEncoding.ps1` to compile the entire compiler encoding
crate and run the native tests at `-O0` and `-O2`. This test enables
`-Collections` and uses a 6 GiB checker limit per stage. It checks the
file format, shared buffers, paged records and the compressor used for
repeated text. The test uses in-memory byte buffers.

Run `./stage0/Test.ps1`, `./stage0/TestTargets.ps1`,
`./stage0/TestLLVM.ps1` and `./stage0/TestRuntime.ps1` for the stage 0
suites. Add `-WithCodec` to TestRuntime.ps1 after building the zlib
filters to check streams with the Rattle decoder as well as .NET.

Run `./Test.ps1` and `./TestControl.ps1` for the checked compiler suites.
Run `./zlib/TestVerification.ps1` after the LLVM build for negative tests,
sample proofs and native checksum and Huffman probes. For a small trusted
zlib stream, run `./zlib/Verify.ps1 -StreamPath ./sample.zlib`. Both native
decoders must agree and AnTT must derive the same bytes from the format
specification. This checks that individual stream.

To compare against zlib and
libdeflate, run `./zlib/Benchmark.ps1 -LLVM -Level 6`. This needs llvm-ar,
Windows tar and the pinned downloads. Results go to
`build/llvm/canterbury-6-summary.csv`. The legacy rustc dialect, adapter
and compiler bootstrap are separate developer workflows.

After building the count example, run the linked Windows program on the
AnTT model and inspect its output and exit status using

```powershell
../../arm64-model/arm64-run/Run.ps1 -PE ./build/count/count.exe
```

The PE runner covers the small compiler's examples and their console
adapter. The zlib filters use separate function-level proofs.

Check the proofs for strict byte arithmetic and unsigned comparisons
against Rattle's MIR operators from the same directory with

```powershell
./tools/antt.exe check -j 1 --no-cache ../../arm64-model/arm64-mir/src
```

The instruction-selection proofs assume a fixed assignment of two locals
to W1 and W0. Arithmetic-only builds also check the expanded expression
tree against Rattle's strict byte operators using the expression theorem.
