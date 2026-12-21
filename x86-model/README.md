# x86-model

This project contains a formal model of x86 processors developed in both Lean and AnTT. The formal processor models are accompanied by a `UserMachine` model (that provides an idealized operating system interface for user-level processes), as well as a runner that executes binaries on the semantics, a set of example programs, and a small verified compiler. The runner and the compiler are only provided as Lean implementations, and the examples are scripts that use the runner.

| Folder | Contents |
|---|---|
| `x86` | The machine: decoder, encoder, instructions, memory order, paging, interrupts and virtual machines (`lean`, `antt`) |
| `x86-user` | Processes under Linux, on top of the machine's instructions and memory (`lean`, `antt`) |
| `x86-run` | Runs binaries and boots Linux on the model (`lean`) |
| `x86-examples` | Linux, Doom, compilers and other software on the model (scripts) |
| `x86-demo` | A small verified compiler for a simple expression language (`lean`) |

The `README.md` files in each sub-directory contain more information about using each component. The model implements the x86 specification as described in the Intel and AMD reference manuals (`x86/docs/COVERAGE.md` lists what is left out), and additionally has specializations for several specific chip families that were observed to deviate from the manuals.

## Building

Build using Lean, installed through [elan](https://github.com/leanprover/elan). To build and use the AnTT versions, follow the build instructions in the `antt` folder. The location of AnTT is controlled through an environment variable:

| Variable | Folder | If unset |
|---|---|---|
| `ANTT_HOME` | AnTT, with `lib` and either `bin/antt` or `target/release/antt` | `antt` comes from `PATH`, and finds its libraries only if `env.sh` has already run with `ANTT_HOME` set |

```
export ANTT_HOME=/path/to/antt-checkout
```

The `env.sh` script puts AnTT on `PATH` and links its libraries. Use `./env.sh ./build_all.sh` to build all Lean and AnTT components, or `lake build` for the Lean ones alone. `x86-run` needs x86-64 Linux and a C compiler, and Linux 6.7 or later to run processes. Both builds leave it out on other systems.

## Demo
