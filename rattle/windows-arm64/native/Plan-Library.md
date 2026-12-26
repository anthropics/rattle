# Native Windows Library Implementation Plan

> **For agentic workers:** REQUIRED SUB-SKILL: Use superpowers:subagent-driven-development or superpowers:executing-plans to implement this plan task-by-task. Steps use checkbox (`- [ ]`) syntax for tracking.

**Goal:** Programs that Rattle builds on Windows ARM64 call Windows directly, and `linux.c` is deleted.

**Architecture:** A build step copies `library/os` and `library/std` and lays Windows files from `native/library` over them. Only `os` declares calls (`kernel32!CreateFileW`); the runtime is Rattle code in `os::windows::runtime`. `mir-native` still makes the code. Each task moves one area out of `linux.c`, so every commit passes `SelfBuild.ps1`.

**Tech Stack:** Rattle, PowerShell 7.4, the Rust tool `mir-native`, clang (until the back end's own plan replaces both).

**Spec:** [Design.md](Design.md). This plan covers steps 1 and 2 of its order of work. Steps 3 to 6, the back end, get a plan of their own after this one, since they build on the names that this one fixes.

Paths below start at `rattle/windows-arm64` unless they start with `library/` or `compiler/`, which are in `rattle/`.

## Global Constraints

- Read `skills/rattle/SKILL.md` before writing any Rattle.
- `rattle/library` and `rattle/compiler` don't change. Edits happen in the copy, by `Update-CompilerText`.
- No table of descriptors, no Linux error numbers, no translated calls.
- System calls are declared in `os/windows/calls.rt` and nowhere else. That file narrows each 32-bit result.
- No name with a `!` takes more than eight operands.
- Text is UTF-8 in Rattle. A name that isn't valid UTF-16 is an error, never a changed name.
- Exit codes and messages stay: 132 after a panic or an abort, 139 after a fault or a full stack, and the texts of `linux.c`'s `rattle_abort` and `on_fault`.
- One heavy build at a time. No command over two minutes; `SelfBuild.ps1` takes about 85 s.
- `$C` below is `build/self/generation 3/rattle_build.exe`. Keep the folder `build/stage0/driver tests 073b4f0d-…`: it has the only first generation.
- Commits end with `Co-Authored-By: Claude Opus 5.6 <noreply@anthropic.com>`, on branch `windows-arm64-support`.

## Review Focus

1. **Output that nobody reads** (`prog | Select-Object -First 1`): the write fails with `BrokenPipe`, and the program neither hangs nor faults. Task 3.
2. **Arguments with quotes, trailing backslashes, or nothing in them:** the program sees what Windows's own rules give. Task 2.
3. **Text outside ASCII typed at a console:** it arrives as UTF-8, not as zeros. Task 3.
4. **A file that another program has open for itself alone:** an error of kind `ResourceBusy`, at once. Task 3.
5. **`read_at` in the middle of plain reads:** the next plain read goes on where the last one ended, though Windows moves the position. Task 4.

## File Structure

| Path | Responsibility |
|---|---|
| `native/Library.ps1` | `New-WindowsLibrary`: copy, lay over, edit, compare hashes |
| `native/library/Edits.ps1` | The checked edits of upstream files |
| `native/library/upstream.txt` | `SHA256 path` of each upstream file that ours replaces whole, with LF line ends |
| `native/library/os/windows.rt` | The module, and `pub mod` for those below |
| `native/library/os/windows/calls.rt` | Declarations |
| `…/error.rt`, `text.rt` | `Code`; UTF-8 to UTF-16 and back, in the caller's buffer |
| `…/runtime.rt` | Start, arguments, stops, faults, pages, threads, waiting |
| `…/file.rt`, `folder.rt`, `process.rt`, `clock.rt` | Safe functions over the calls. No heap |
| `native/library/std/…` | Files that replace the one at the same path in `library/std/src`, and the new `os/windows.rt` |
| `native/tests/library/NAME.rt` | One test program for each area |
| `TestLibrary.ps1` | Builds and runs them |

`mir-native` provides names that start with `rattle!`, for what only a back end knows. The next plan's back end has to provide the same:

| Name | Gives |
|---|---|
| `rattle!main` | Calls the program's `main`. The result is its status, or 0 |
| `rattle!address:thread_start`, `rattle!address:on_fault` | The code address of that function of `os::windows::runtime` |

---

### Task 1: The overlay, and a first direct call

**Files:**
- Create: `native/Library.ps1`, `native/library/Edits.ps1`, `native/library/upstream.txt`, `native/library/os/windows.rt`, `native/library/os/windows/calls.rt`, `native/library/os/windows/error.rt`, `native/library/std/os/windows.rt`, `TestLibrary.ps1`, `native/tests/library/calls.rt`
- Modify: `BuildNative.ps1`, `native/body.rs` (`Intrinsic::SystemCall`), `native/main.rs` (`declare_called`)

**Interfaces:**
- Produces: `New-WindowsLibrary([string]$Destination)`, which returns `@{ 'library/os' = PATH; 'library/std' = PATH }`, the roots `os/lib.rt` and `std/lib.rt` in the copy.
- Produces: `Edit-Library([string]$Os, [string]$Std)` in `Edits.ps1`.
- Produces: `os::windows::error::{Code, last}`: `#[derive(Clone, Copy, PartialEq, Eq)] pub struct Code(pub u32)` and `pub fn last() -> Code`.
- Produces: `std::os::windows::process_id() -> u32`.
- Produces: `TestLibrary.ps1 -Compiler PATH [-Only NAME,..]`. It builds each program into `build/native/library-tests/NAME`, runs it in an empty folder `work` in there, and wants exit code 0 and the output `ok`. The first line `//= exit N` changes the code that it wants, and a file `NAME.txt` the output.

- [ ] **Step 1: Write the failing test** `native/tests/library/calls.rt`

```rattle
#![dialect(Rust)]

fn main() {
    let id = std::os::windows::process_id();
    assert!(id != 0 && id % 4 == 0);
    assert!(id == std::os::windows::process_id());
    println!("ok");
}
```

- [ ] **Step 2: Run it.** `pwsh TestLibrary.ps1 -Compiler $C -Only calls`. Expected: the compiler finds no `windows` in `std::os`.
- [ ] **Step 3: Write `New-WindowsLibrary`.** Copy the targets of symbolic links, not the links (106 files are links). Copy only what changed, so that an unchanged build stays fast. Compare each replaced file with `upstream.txt` and throw `Upstream changed PATH. Port the change to native/library, then update upstream.txt.` if they differ. `BuildNative.ps1` puts both roots in `$roots`.
- [ ] **Step 4: Declare the calls.** `kernel32!GetCurrentProcessId`, `kernel32!GetLastError`, each as a private `unsafe fn raw_..() -> isize` with a public wrapper that narrows. `Edits.ps1` adds `pub mod windows;` to `os/lib.rt` and to `std/os.rt`.
- [ ] **Step 5: Teach `mir-native` the names.** In `body.rs`, a name `DLL!FUNCTION` becomes `call i64 @FUNCTION(i64, ..)`, with exactly the operands given, and `declare_called` declares it `dllimport`. More than eight operands is an `Err`. Names without a `!` stay as they are for now.
- [ ] **Step 6: Run the test.** Expected: `calls` passes. Then change one byte of a copy of `upstream.txt`'s first hash and check that the build stops with the message of step 3; change it back.
- [ ] **Step 7: Run `SelfBuild.ps1 -Compiler $C` and `TestNative.ps1 -Compiler $C`.** Expected: both pass.
- [ ] **Step 8: Commit** `Lay a Windows library over the copy and call DLLs directly`.

### Task 2: The runtime in Rattle

**Files:**
- Create: `native/library/os/windows/runtime.rt`, `native/library/os/windows/text.rt`, `native/tests/library/{runtime,threads,arguments,bounds,overflow_stack,fault}.rt`
- Modify: `native/body.rs`, `native/main.rs`, `native/program.rs`, `native/linux.c`, `native/linux-test.c`, `native/library/os/windows/calls.rt`, `TestLibrary.ps1`

**Interfaces:**
- Consumes: `Code`, `last` (task 1).
- Produces, in `os::windows::text`: `pub fn to_wide(text: &[u8], out: &mut [u16]) -> Result<usize, Code>` and `pub fn to_narrow(units: &[u16], out: &mut [u8]) -> Result<usize, Code>`. An empty `out` gives the size that is needed. Text that isn't valid gives `Code(1113)`.
- Produces, in `os::windows::runtime`, the functions that a back end calls by path. The next plan relies on these:

```rattle
pub fn start() -> !;
pub fn thread_start(block: *mut u8) -> u32;
pub fn on_fault(information: *const u8) -> i32;
pub fn abort(kind: u32) -> !;                          // 0 to 4, as in mir.rs's AbortKind
pub fn unsupported(text: *const u8, size: usize) -> !;
pub fn report(text: *const u8, size: usize) -> isize;  // core's system call `report`
pub fn map_pages(size: usize) -> *mut u8;              // null if refused
pub fn unmap_pages(start: *mut u8, size: usize);
pub fn remap_pages(start: *mut u8, size: usize, new_size: usize) -> *mut u8;  // always null
pub fn spawn(entry: unsafe fn(*mut u8), argument: *mut u8, stack: u64) -> bool;
pub fn wait(word: *const u32, expected: u32, has_timeout: u32, nanoseconds: u64);
pub fn wake(word: *const u32, count: u32);
```

- [ ] **Step 1: Write the failing tests.** All use `#![dialect(Rust)]`.
  - `bounds.rt` (`//= exit 132`): prints `start`, then reads `items[env::args().count() + 1]` of `[1u8, 2]`. The error output has to contain `panicked at` and `index`. Today it is empty, since `linux.c` lacks `report`.
  - `overflow_stack.rt` (`//= exit 139`): recurses without end. The error output is `stack overflow`.
  - `fault.rt` (`//= exit 139`): reads address 16. The error output starts with `fault c0000005 at image offset`.
  - `runtime.rt`: a `Vec<u8>` grown by pushing to 64 MiB holds what was pushed; 100 rounds of allocating and freeing 16 MiB succeed.
  - `threads.rt`: 8 threads add 100,000 times each to one `Mutex<u64>` and one `AtomicU64`, and both give 800,000. A `Condvar` hands a turn to and fro 1,000 times. A `thread_local!` starts afresh in each thread. `Condvar::wait_timeout` of 30 ms returns after 25 ms to 2 s.
  - `arguments.rt`: prints each of `env::args().skip(1)` in brackets on its own line, then the value of the variable `RATTLE_TEST`.
- [ ] **Step 2: Extend `TestLibrary.ps1`.** `NAME.err` has a text that the error output has to contain. `arguments` runs with `ProcessStartInfo.Arguments` set to these raw strings, and `RATTLE_TEST` set to `tö €😀`:

| Raw | Expected |
|---|---|
| `one "two words" tö😀` | `[one]` `[two words]` `[tö😀]` |
| `"" x` | `[]` `[x]` |
| `"a\"b" c\"d` | `[a"b]` `[c"d]` |
| `"C:\dir\\" next` | `[C:\dir\]` `[next]` |
| `a\\b "a\\b"` | `[a\\b]` `[a\\b]` |
| `"a""b"` | `[a"b]` |

- [ ] **Step 3: Run them.** Expected: `bounds` fails on the missing message, the others pass against `linux.c`, which shows that the tests are right. If `"a""b"` differs with `linux.c`, keep the row: it is the rule of the C runtime.
- [ ] **Step 4: Write `runtime.rt`.** The behavior is that of `linux.c`'s functions of the same names, with these decisions:
  - `start` registers `on_fault` (`AddVectoredExceptionHandler`), sets the error mode and UTF-8 output, fills the block that `core::operations::inputs()` points to, and runs `rattle!main` on a thread with 1 GiB of reserved stack. It ends with `TerminateProcess`.
  - Arguments are split here, by the table above, so `shell32` isn't needed. Environment variables whose name is empty, such as `=C:`, are left out.
  - Memory for a thread's block and the inputs comes from `HeapAlloc(GetProcessHeap())`, since `os` has no heap.
  - Threads come from `CreateThread`, with twice the stack asked for and 1 MiB more, at most 0xf0000000. `thread_start` frees the block, then calls the entry.
  - `on_fault` allocates nothing, and writes the number in hexadecimal from an array on its stack.
- [ ] **Step 5: Connect `mir-native`.** Each `@rattle_..` runtime call becomes a call of the function at `path_id(&["os", "windows", "runtime", NAME])`, which `Program::instance` then also emits. `start` is a second root beside `main`. `data.ll` defines `@main` as a call of `start`, and `@rattle_input_bounds` as zeroed. `rattle!main` and the two `rattle!address:` names follow the table above. The system call `report` goes to `runtime::report`.
- [ ] **Step 6: Shrink `linux.c`.** Remove its stops but for what its own code uses, pages, threads, and entry. Its standard handles are set up by a function marked `__attribute__((constructor))`. `linux-test.c` gets a `main` of its own and loses the checks of what is gone.
- [ ] **Step 7: Run** `TestLibrary.ps1`, `TestNative.ps1` and `SelfBuild.ps1`. Expected: all pass, `bounds` too.
- [ ] **Step 8: Commit** `Write the Windows runtime in Rattle`.

### Task 3: Errors, files and the console

After this task the compiler makes no Linux call, which is step 1 of the design.

**Files:**
- Create: `native/library/os/windows/file.rt`, `native/library/std/os/windows/wide.rt`, `native/tests/library/{files,errors,console,output}.rt`
- Create, as replacements in `native/library/std`: `io/error_kind.rt`, `third_party/llvm_libc/error_texts.rt`, `fs/path.rt`, `fs/file.rt`, `fs/file/calls.rt`, `fs/file/other_calls.rt`, `fs/options.rt`, `fs/status.rt`, `fs/metadata.rt`, `fs/extended.rt`, `fs/system.rt`, `fs/create.rt`
- Modify: `Edits.ps1`, `upstream.txt`, `calls.rt`, `native/body.rs` (`SYSTEM_CALLS`), `native/linux.c`, `TestLibrary.ps1`

**Interfaces:**
- Consumes: `Code`, `to_wide`, `to_narrow`.
- Produces, in `os::windows::file`. A file is a handle in 32 bits; 0, 1 and 2 stand for the standard handles, and no handle has those values, since the low two bits of one are always 0:

```rattle
pub fn open(path: &[u16], access: u32, creation: u32, flags: u32) -> Result<u32, Code>;  // shares reading, writing and deleting
pub fn close(file: u32) -> Result<(), Code>;
pub fn read(file: u32, buffer: &mut [u8]) -> Result<usize, Code>;   // 0 at the end, also of a pipe
pub fn write(file: u32, bytes: &[u8]) -> Result<usize, Code>;
pub fn seek(file: u32, distance: i64, origin: u32) -> Result<u64, Code>;
pub fn set_size(file: u32, size: u64) -> Result<(), Code>;
pub fn status(file: u32) -> Result<Status, Code>;
pub fn is_console(file: u32) -> bool;
#[derive(Clone, Copy)]
pub struct Status { pub attributes: u32, pub is_disk: bool, pub size: u64, pub volume: u32, pub index: u64,
    pub links: u32, pub created: u64, pub accessed: u64, pub written: u64 }  // times as Windows counts them
```

- Produces, in `std::os::windows::wide`: `pub(crate) fn of_path(path: &[u8]) -> io::Result<Vec<u16>>` (absolute, ending in a zero, with `\\?\` or `\\?\UNC\` if it has 248 units or more), and `pub(crate) fn text_of(units: &[u16]) -> io::Result<String>`.
- `Errno(pub u16)` keeps its name and holds Windows's number.

- [ ] **Step 1: Write the failing tests.** Each program ends by printing `ok`.
  - `errors.rt`: `File::open("none")` has `raw_os_error() == Some(2)` and kind `NotFound`, and shows as `entity not found (os error 2)`; `none/x` gives 3 and `NotFound`; opening a folder for writing gives 5 and `PermissionDenied`; `create_new` on a file that is there gives 80 and `AlreadyExists`; a name with a zero byte in it is `InvalidInput`; the name of one byte 0xff is an error; `Error::from_raw_os_error(4)` is returned by `write_all` and not tried again without end.
  - `files.rt`: write, read, append, truncate, seek from each of the three places, seek before the start (an error); reading a file that is open for writing alone is an error; two appending handles leave both texts; `metadata().len()` past 4 GiB after `set_len(5 << 30)`; the name `ö😀.txt`; a path of 400 characters; `fs::write` then `fs::read` of 3 MiB; the name `NUL` takes writes and reads as empty.
  - `console.rt`: reads one line and prints its bytes in decimal.
  - `output.rt`: writes 100,000 lines and ends with code 3 at the first error of kind `BrokenPipe`.
- [ ] **Step 2: Extend `TestLibrary.ps1`.**
  - `errors` runs while PowerShell holds `held.txt` open with `FileShare.None`; the program expects 32 and `ResourceBusy` within 1 s.
  - `output` runs with a pipe that the test closes after one line. Expected: code 3 within 10 s.
  - `console` runs twice: with `é€😀` and a newline in UTF-8 on a pipe, and in a hidden console of its own, whose input buffer the test fills by `WriteConsoleInputW`. Expected both times: `195 169 226 130 172 240 159 152 128 10`.
- [ ] **Step 3: Run them.** Expected: `errors` and the second `console` fail. `linux.c` gives Linux's numbers, and reads a console as bytes.
- [ ] **Step 4: Write the replacements.** Decisions that the tests don't show:
  - Upstream's `INTERRUPTED` is 4, which is `ERROR_TOO_MANY_OPEN_FILES` here. No Windows number means interrupted, so the edited `unless_interrupted` never says so for a `Code`. `BAD_DESCRIPTOR` becomes 6.
  - A console is read by `ReadConsoleW`. Half of a pair of surrogates at the end of a read is kept for the next one. Ctrl+Z at the start of a line is the end.
  - Appending opens with `FILE_GENERIC_WRITE` without `FILE_WRITE_DATA`, so Windows itself writes at the end.
  - Truncation follows opening by `set_size(0)`, since `CREATE_ALWAYS` would reset attributes.
  - Every open has `FILE_FLAG_BACKUP_SEMANTICS`, so that a folder has metadata too.
  - `Metadata` holds a `Status`. Attributes 0x10 mean a folder, and a reparse point whose tag is a link or a junction means a link.
  - A number shows as the text of its kind, then `(os error N)`. Kinds by number, and `Uncategorized` for the rest:

| Kind | Numbers |
|---|---|
| `NotFound` | 2, 3, 15, 53, 67 |
| `PermissionDenied` | 5, 1314 |
| `AlreadyExists` | 80, 183 |
| `ResourceBusy` | 32, 33, 170, 1224 |
| `OutOfMemory` | 8, 14, 1455 |
| `StorageFull` / `QuotaExceeded` | 39, 112 / 1816 |
| `BrokenPipe` | 109, 232 |
| `InvalidInput` | 6, 87, 131 |
| `InvalidFilename` / `InvalidData` | 123, 206 / 1113 |
| `NotADirectory` / `IsADirectory` / `DirectoryNotEmpty` | 267 / 336 / 145 |
| `CrossesDevices` / `TooManyLinks` | 17 / 1142 |
| `ReadOnlyFilesystem` / `FileTooLarge` | 19 / 223 |
| `Unsupported` / `TimedOut` | 1, 50 / 121, 258 |

- [ ] **Step 5: Remove from `linux.c`** and `SYSTEM_CALLS`: `read`, `write`, `open`, `openat`, `close`, `fstat`, `stat`, `lstat`, `newfstatat`, `statx`, `lseek`, `ftruncate`, `mkdir`, `mkdirat`, unless an area that is still to come uses one. Then that one goes with it.
- [ ] **Step 6: Run** all three scripts. Expected: they pass, and `grep -ho '@rattle_sys_[a-z0-9_]*' "build/self/generation 3/ir/"*.ll` prints nothing.
- [ ] **Step 7: Commit** `Open, read and write files through Windows itself`.

### Task 4: Positioned and vectored I/O, locks and syncing

**Files:**
- Create: `native/tests/library/positions.rt`, `native/tests/library/locks.rt`, and as replacements `fs/file/offsets.rt`, `fs/control.rt`
- Modify: `file.rt`, `Edits.ps1` (`io/vectored.rt`, `io/seek.rt`), `upstream.txt`, `calls.rt`, `linux.c`, `body.rs`

**Interfaces:**
- Consumes: `os::windows::file` (task 3).
- Produces, there: `read_at(file: u32, buffer: &mut [u8], offset: u64) -> Result<usize, Code>`, `write_at(file: u32, bytes: &[u8], offset: u64) -> Result<usize, Code>`, `flush(file: u32) -> Result<(), Code>`, `lock(file: u32, is_exclusive: bool, waits: bool) -> Result<bool, Code>` (`false`: held by another), `unlock(file: u32) -> Result<(), Code>`.
- Produces: `std::os::windows::fs::FileExt`, with the methods that upstream's `os::unix::fs::FileExt` has.

- [ ] **Step 1: Write the failing tests.**
  - `positions.rt`: of `0123456789`, `read` 3 bytes, `read_at` 2 at 7 gives `78`, and the next `read` of 3 gives `345`; the same with `write_at` and `write`; `read_at` past the end gives 0; `read_exact_at` past the end is `UnexpectedEof`; an offset of 5 GiB works; `write_vectored` of `ab`, nothing and `cde` writes `abcde`; `read_vectored` fills two buffers in turn.
  - `locks.rt`: with two handles on one file, an exclusive lock makes `try_lock` and `try_lock_shared` on the other give `WouldBlock`; two shared locks coexist; `unlock` frees it; a locked file can still be read and written by the other handle; `lock` in another thread waits until the first lets go; `sync_all` and `sync_data` succeed, also on a file that is open for reading.
- [ ] **Step 2: Run them.** Expected: the compiler finds no `std::os::windows::fs`.
- [ ] **Step 3: Implement.** `read_at` and `write_at` save the position, use `OVERLAPPED`, and restore it. The documentation says that this holds unless another thread uses the same file's position meanwhile. Locks cover one byte at 0x7fffffff_fffffffe, as in `linux.c`, so they stay advisory. A vectored call is one plain call for each buffer that isn't empty, and stops at the first that is cut short. `flush` treats number 5 as success.
- [ ] **Step 4: Remove from `linux.c`:** `pread64`, `pwrite64`, `readv`, `writev`, `preadv`, `pwritev`, `fsync`, `fdatasync`, `flock`, and the lists behind them.
- [ ] **Step 5: Run** all three scripts. Expected: pass.
- [ ] **Step 6: Commit** `Add positioned I/O, locks and syncing for Windows`.

### Task 5: Windows paths

**Files:**
- Create: `native/tests/library/paths.rt`, and as replacements `path/components.rt`, `path/key.rt`
- Modify: `Edits.ps1` (`path.rt`, `path/buffer.rt`, `path/queries.rt`), `upstream.txt`

**Interfaces:**
- Produces: `std::path::{MAIN_SEPARATOR, MAIN_SEPARATOR_STR, is_separator}` for Windows, and `PrefixComponent::kind(self) -> Prefix`, with `Prefix::{Disk(u8), Unc(server, share), Verbatim(name), VerbatimDisk(u8), VerbatimUnc(server, share), DeviceNs(name)}`, as in Rust.

- [ ] **Step 1: Write the failing test** `paths.rt`, with these assertions:

| Expression | Value |
|---|---|
| `Path::new("a").join("b")` | `a\b` |
| `Path::new("a\\").join("b")`, `Path::new("a/").join("b")` | `a\b`, `a/b` |
| `Path::new("C:\\a").join("D:\\b")`, `.join("\\b")` | `D:\b`, `C:\b` |
| Components of `C:\a/.\b\..\c` | `Prefix(C:)`, `RootDir`, `a`, `b`, `ParentDir`, `c` |
| Components of `\\srv\share\x` | `Prefix(\\srv\share)`, `RootDir`, `x` |
| `is_absolute` of `C:\a`, `\\s\t\a`, `\a`, `C:a`, `a` | true, true, false, false, false |
| `Path::new("C:\\a\\b.tar.gz")`: `parent`, `file_name`, `file_stem`, `extension` | `C:\a`, `b.tar.gz`, `b.tar`, `gz` |
| `Path::new("C:\\").parent()`, `Path::new("C:\\").file_name()` | `None`, `None` |
| `Path::new("a/b") == Path::new("a\\b")`, and both as keys of one `HashMap` | true, one entry |
| `Path::new("c:\\a").starts_with("C:\\")` | true |
| `Path::new("\\\\?\\C:\\a/b")` components | `Prefix(\\?\C:)`, `RootDir`, `a/b` |

- [ ] **Step 2: Run it.** Expected: it fails at the first assertion with `a/b`.
- [ ] **Step 3: Implement.** Case is ignored in a drive's letter and nowhere else, as in Rust. In a verbatim path only `\` separates.
- [ ] **Step 4: Run** all three scripts. Expected: pass, with the compiler's MIR equal in both generations.
- [ ] **Step 5: Commit** `Give paths drives, shares and backslashes`.

### Task 6: Folders, metadata and links

**Files:**
- Create: `native/library/os/windows/folder.rt`, `native/tests/library/folders.rt`, `native/tests/library/metadata.rt`, and as replacements `fs/directory.rt`, `fs/tree.rt`, `fs/remove.rt`, `fs/rename.rt`, `fs/links.rt`, `fs/times.rt`, `fs/attributes.rt`, `fs/ownership.rt`, `os/unix.rt`
- Modify: `Edits.ps1`, `upstream.txt`, `calls.rt`, `linux.c`, `body.rs`

**Interfaces:**
- Consumes: `wide::of_path`, `wide::text_of`, `Status`, Windows paths (task 5).
- Produces, in `os::windows::folder`, each taking paths that end in a zero: `create(path: &[u16]) -> Result<(), Code>`, `remove(path: &[u16]) -> Result<(), Code>`, `remove_file(path: &[u16]) -> Result<(), Code>`, `rename(from: &[u16], to: &[u16], replaces: bool) -> Result<(), Code>`, `link(original: &[u16], link: &[u16]) -> Result<(), Code>`, `set_attributes(path: &[u16], attributes: u32) -> Result<(), Code>`, `set_times(file: u32, accessed: Option<u64>, written: Option<u64>) -> Result<(), Code>`, `final_path(file: u32, out: &mut [u16]) -> Result<usize, Code>`, and `Listing` with `first(pattern: &[u16]) -> Result<Listing, Code>`, `next(&mut self) -> Result<bool, Code>`, `name(&self) -> &[u16]`, `status(&self) -> Status`. Dropping a `Listing` closes it.

- [ ] **Step 1: Write the failing tests.**
  - `folders.rt`: `create_dir` twice gives 183; `create_dir_all("p/q/r")` twice succeeds; 700 files named `ö file N` are all listed once, without `.` and `..`; an entry's `path()` is `d\` and its name; `remove_dir` of a full folder gives 145 and `DirectoryNotEmpty`; `remove_file` of a folder is an error; `rename` replaces a file, even one that is open for reading; `remove_dir_all` removes a tree that holds a read-only file and a junction, and leaves the junction's target alone; a file whose name has half of a surrogate pair gives one entry that is an `Err`, and the rest are still listed; `remove_dir_all` works at a depth of 400 characters; a folder on the root of the drive lists.
  - `metadata.rt`: `is_dir`, `is_file`, `len`; `modified()` is within 5 s of `SystemTime::now()`; `set_modified` to 2001-02-03 reads back the same; `set_permissions` with `set_readonly(true)` makes a write give `PermissionDenied`, and `false` undoes it; `hard_link` gives two names with one content; `exists` is false for `none`, and true for a file held open for itself alone; `canonicalize("d/../d")` is absolute, has no `\\?\` and ends in `\d`; `fs::copy` returns the number of bytes and copies 3 MiB.
- [ ] **Step 2: Run them.** Expected: `folders` fails with 17 in place of 183.
- [ ] **Step 3: Implement.** `TestLibrary.ps1` makes the junction beforehand with `New-Item -ItemType Junction`, and the file with the broken name too. `fs::copy` reads and writes in blocks of 64 KiB and passes on the read-only attribute. `symlink`, `chown`, file modes and user numbers are left out, so using one doesn't compile. `rename` sets `MOVEFILE_REPLACE_EXISTING`, and never copies between volumes.
- [ ] **Step 4: Remove from `linux.c`:** all paths, folders, renaming, `access`, `faccessat` and file status.
- [ ] **Step 5: Run** all three scripts. Expected: pass.
- [ ] **Step 6: Commit** `List, make, move and remove folders through Windows`.

### Task 7: Environment, clocks, random bytes and processors

**Files:**
- Create: `native/library/os/windows/process.rt`, `native/library/os/windows/clock.rt`, `native/tests/library/environment.rt`, `native/tests/library/clocks.rt`, and as replacements `fs/working.rt`, `time/clock.rt`, `thread/sleeping.rt`, `thread/parallelism.rt`, `io/terminal.rt`
- Modify: `Edits.ps1` (`env.rt`, `env/strings.rt`, `collections/hash_map/random_state.rt`, `thread/builder.rt`), `upstream.txt`, `calls.rt`, `linux.c`, `body.rs`

**Interfaces:**
- Produces, in `os::windows::process`: `current_folder(out: &mut [u16]) -> Result<usize, Code>`, `set_current_folder(path: &[u16]) -> Result<(), Code>`, `executable(out: &mut [u16]) -> Result<usize, Code>`, `temporary_folder(out: &mut [u16]) -> Result<usize, Code>`, `random(out: &mut [u8]) -> Result<(), Code>` (`bcrypt!BCryptGenRandom` with flag 2), `processors() -> u32`.
- Produces, in `os::windows::clock`: `now() -> u64` (100 ns since 1601, `GetSystemTimePreciseAsFileTime`), `ticks() -> u64` (nanoseconds, from `QueryPerformanceCounter`), `sleep(nanoseconds: u64)`.

- [ ] **Step 1: Write the failing tests.**
  - `environment.rt`: `current_dir()` has a drive and no `/`; after `set_current_dir("d")` it ends in `\d`, also with a path of 200 characters; `current_exe()` ends in `environment.exe`; `temp_dir()` is a folder; `home_dir()` equals `USERPROFILE`; `split_paths("C:\\a;\"C:\\b;c\"")` gives `C:\a` and `C:\b;c`; `var("path")` equals `var("PATH")`; `consts::OS` is `windows`, `ARCH` is `aarch64`, `FAMILY` is `windows`, `EXE_SUFFIX` is `.exe`; two `RandomState`s differ; `stdout().is_terminal()` is false under the test.
  - `clocks.rt`: `Instant` never goes back in 100,000 readings; sleeping 30 ms takes 25 ms to 2 s; `SystemTime::now()` is within 5 s of the time that the test passes as an argument; `available_parallelism()` equals the number that the test passes.
- [ ] **Step 2: Run them.** Expected: `environment` fails, since the folder starts with `/`.
- [ ] **Step 3: Implement.** Names of variables ignore case for ASCII letters. `thread/builder.rt`'s refusal becomes number 8.
- [ ] **Step 4: Remove the rest of `linux.c`'s calls** from it and from `SYSTEM_CALLS`. Both are then empty but for the constructor.
- [ ] **Step 5: Run** all three scripts. Expected: pass.
- [ ] **Step 6: Commit** `Read the environment and the clocks from Windows`.

### Task 8: Build for `aarch64-windows`

**Files:**
- Create: `native/Compiler.ps1`, `native/tests/library/target.rt`
- Modify: `BuildNative.ps1`, `Design.md`

**Interfaces:**
- Produces: `New-WindowsCompiler([string]$Destination)`, which returns roots for `compiler/driver` and `compiler/resolve`, made as in task 1.

- [ ] **Step 1: Write the failing test** `target.rt`: starts with `#![targets("aarch64-windows")]`, and asserts `cfg!(windows)`, `cfg!(target_arch = "aarch64")`, `cfg!(target_os = "windows")` and `!cfg!(unix)`.
- [ ] **Step 2: Run it** with `$C`. Expected: the compiler refuses the target, which `std` doesn't name.
- [ ] **Step 3: Edit the copy.** In `driver/src/outputs.rt`, `TARGET` becomes `BuildTarget::Arm64Windows`, and `lay_out` also accepts a crate that names only `X64Linux`. In `resolve/src/collect/options.rt`, a crate that names no target supports both. The compiler's own crates name only Linux, and what a crate really needs from Linux stops the build in task 9. Say so in `Design.md`'s "Target".
- [ ] **Step 4: Run `SelfBuild.ps1`** with `$C`, then `TestLibrary.ps1` and `TestNative.ps1` with the compiler that it made. Expected: all pass.
- [ ] **Step 5: Commit** `Build programs for aarch64-windows`.

### Task 9: Delete `linux.c`

**Files:**
- Delete: `native/linux.c`, `native/linux-test.c`
- Create: `native/tests/refused/socket.rt`
- Modify: `native/body.rs`, `native/main.rs`, `BuildNative.ps1`, `TestLibrary.ps1`, `README.md`, `Bootstrap.md`, `Design.md`

- [ ] **Step 1: Write the failing test.** `socket.rt` calls `std::net::TcpStream::connect("127.0.0.1:80")`. The build has to fail, and to name `socket` and the function that calls it.
- [ ] **Step 2: Run it.** Expected: it builds, and the call gives -38.
- [ ] **Step 3: Make it an error.** A system call without a `!`, other than `report`, ends `mir-native` with `error: FUNCTION calls NAME, which Windows doesn't have`, one line for each. Remove `SYSTEM_CALLS`.
- [ ] **Step 4: Delete both C files,** and `linux.c`, `-lshell32` from `BuildNative.ps1`. Link with `-lsynchronization -lbcrypt`.
- [ ] **Step 5: Check the imports.** `TestLibrary.ps1` runs `llvm-readobj --coff-imports` on the finished compiler. Only `KERNEL32.dll`, `bcrypt.dll`, `api-ms-win-core-synch-l1-2-0.dll` and, until the next plan, `api-ms-win-crt-*.dll` may be there.
- [ ] **Step 6: Run everything:** `TestLibrary.ps1`, `TestNative.ps1`, `SelfBuild.ps1` from `$C`, and `SelfBuild.ps1` from the first generation in `build/stage0/driver tests 073b4f0d-…/out/rattle-build.exe`. Expected: all pass, and both self-builds make the same executable. Compare the time of the front end on itself with the 4.4 s from before.
- [ ] **Step 7: Correct the documents:** no `linux.c` in `README.md` and `Bootstrap.md` but in their history, and `Design.md` marks steps 1 and 2 as done.
- [ ] **Step 8: Commit** `Delete the Linux layer`, push, and update the description of PR #1659.
