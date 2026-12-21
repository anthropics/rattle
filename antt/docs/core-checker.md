# `antt-core`: a checker with no elaborator

`antt-core` has the proved kernel (`kernels/proved`, `kernel/proved.md`) check finished items again, from an empty kernel, and prints what a theorem states and rests on.
So it is a second check, though not an independent one, of `antt check`, whose verdicts are the main kernel's (`kernels/judge`).
With `--kernel new` the main kernel checks them in its place, and with `--kernel both` each does. "The kernel" below is the one that was chosen.
It links no part of the elaborator, its cache or its loader; the gate holds it to that. `antt check` does not call it.
A program that links the elaborator gets the second check while it runs if it is built by `tools/cfg/recheck.toml`; the theorem doesn't cover that.

```
cargo build --release -p antt -p antt-core
ANTT_CACHE_DIR=/tmp/empty target/release/antt check lib
target/release/antt-core --show std.Nat.add_comm /tmp/empty
```

## Inputs

| input | what is read |
|---|---|
| a folder | each `.oantt` file in it and in its folder `long/`: a cache folder, or the output of a step of a build |
| a file `X.a` | each member of a GNU `ar` archive, but for its table of names and what Rattle's driver keeps there (`rests/`, `sum/all`, `/passes`) |
| a file `X.core.antt` | core text, such as `antt print FILE.antt` writes; it must follow inputs that have the modules below, and not the module itself. A print with `--standalone` is refused if it copies items of `Prim` |

An input must follow those that it uses. Within a folder or an archive the program finds the order itself. A second file of a module must hold the same items as the first.
Checked files must be of this build's format. Record packs are not read, nor are the items of a part (a file with a module's statements alone, `packaging.md`).
So a build in steps wants every step's whole files; libraries that are shipped as parts are refused.

| option | |
|---|---|
| `--kernel proved\|new\|both` | which kernel checks; the proved one by default, which runs on Linux alone. `both` reads the inputs twice, for the main kernel and then for the proved one, whose run is printed; it passes only if both pass, and the inputs must not change meanwhile. If the option is given, a line `kernel: …` begins each run |
| `--show NAME` | (the kernel's name, as `antt print` shows it) prints the definition's statement, after all that the statement mentions, directly or not; then what the body rests on. It does not print the body. The kernel's definitions that an input can name (`Prim.Fiber`, `Prim.IsContr` and `Prim.Equiv`) are named, not printed |
| `--allow-axioms NAME,…` | the items with no proof that you accept; each one in use is printed with all that it mentions |
| `--hashes` | in place of each item that `--show` or an axiom would print, a line `-- content hash of NAME: …` (`export-format.md`): for a definition the hashes of its interface and its body, for a shown statement that of its term. A hash covers the item's own terms and other items by name, so compare all lines |
| `--allow-native-ext EXT,…`, `--step-limit N`, `--memory-limit SIZE`, `--arena-nodes N`, `--process-memory SIZE` | as for `antt check`. A stop at `--process-memory` names the items that were being checked, and the bodies that had met a limit |
| `--stack-size SIZE` | the stack of each thread that checks, from 64MiB to 1024GiB; 1GiB by default. The proved kernel recurses on it |
| `-j N` | threads; one by default. Each item is checked once those that it names are in, and a sealed body that nothing opens after its type. If such a body meets the limit of steps, memory or stack, or fills a table of its task, it is named, the rest is checked, and the status is 3. If a check asks for such a body, all is read and checked again with no body held back; if the system refuses memory, on one thread. If anything else is refused or meets a limit (but that of the process, or of the main kernel's 2²⁶ items and 8 GiB of terms, near which fewer threads may pass), a session checks the inputs in order, up to the first fault, to find the words; that run can't pass. So the inputs must not change meanwhile |

No project file is read: extensions and axioms come by these options alone, and only AnTT's own extensions can be enabled.

