# Can Rattle build itself on Windows ARM64?

**No.** The Windows Stage 0 driver can build and run small parts of the
compiler. Both upstream entry points exclude Windows, and changing their
target declarations exposes further dependencies. No Windows Stage 1
compiler has been built.

## Reproduce the readiness check

From the repository root in PowerShell 7.4 or newer, run either command.

```powershell
./rattle/windows-arm64/stage0/BootstrapReadiness.ps1 -InventoryOnly
./rattle/windows-arm64/stage0/BootstrapReadiness.ps1
```

The inventory needs only the checkout. The full run executes trusted test
programs on Windows ARM64. It uses [Stage0.ps1](Stage0.ps1) with the
[LLVM backend](README.md#llvm-backend-for-reference-mir), the Windows
runtime, a release AnTT checker and a 4 GiB checker limit per probe.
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

## What reached the compiler

The entry probes submit each CLI source tree alone. Both returned
`crate excludes selected target`. Copies with only the root target changed
to `aarch64-windows` returned `an import names nothing that is visible`.
These runs omit the compiler dependencies, including `cli` and `pool`.
The diagnostic does not identify a particular missing import.

The library probes include their compiler dependencies in build order
and use Windows Stage 0 [core](stage0/core.rt) and [std](stage0/std/lib.rt).
The driver exposes all earlier libraries to each later one. The four
native controls run generated code. The other probes request MIR only.

| Input | Change in the probe | Result |
| --- | --- | --- |
| [step.rt](../compiler/base/stack/src/step.rt) | Unchanged module in a harness matching `Step::Call(40, 2)` | Native exit 42 |
| [wide_limits](../compiler/limits/optimizing/src/lib.rt) | Windows target, harness doubles `REGISTER_BITS` | Native exit 42 |
| [os](../library/os/src/lib.rt) | Unchanged library | Unresolved import |
| [limits](../compiler/limits/src/lib.rt) | Windows target | No such macro |
| [machine](../compiler/backend/x86/machine/src/lib.rt) | Windows target | Core lacks a trait |
| [memo](../compiler/base/memo/src/lib.rt) | Windows target | Unresolved import |
| [file_header](../compiler/cli/header/src/lib.rt) | Windows target, header and version round trip | Native exit 42 |
| [bootstrap_args](examples/arguments.rt) | Argument handling in a standalone program | Native exit 42 |

Individual enum tests failed deriving `Debug` (missing macro), `Eq`
(missing trait) and `PartialEq` (unsatisfied bound). Separate probes
also failed to resolve `std::fs::File`, `std::io::Write`,
`std::sync::KeyedOnce` and `std::marker::Model`. The `split_at_checked`
probe now produces MIR.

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

This exercises the in-memory file format with synthetic version bytes.
[The CLI](../compiler/cli/src/header.rt) still needs to check the compiler
hash, file kind and version contents, and read and write real files.

## Next milestones

1. **Bring up the bootstrap CLI.** Add file operations, diagnostics and
   the required synchronization interfaces.
   [Disk I/O](../compiler/cli/src/disk.rt) uses Unix extensions.
2. **Build across crates.** Generate the missing roots and support staged
   dependency interfaces. Stage 0 currently encodes all inputs in one AnTT
   evaluation. Upstream builds interfaces, codegen interfaces and objects
   per crate.
3. **Emit Windows programs from Rattle.** The [driver](../compiler/driver/src/outputs.rt)
   selects `X64Linux` and the [backend](../compiler/backend/codegen/src/program.rt)
   selects Linux startup. Stage 1 needs a Windows ARM64 output path to
   build Stage 2. The full compiler also links a Rust AnTT image through
   the upstream Linux build. That integration needs a Windows equivalent.
