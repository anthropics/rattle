# Examples

This folder contains several examples of real-world software successfully executing on our formal model of x86 processors. Each folder has one command, `run.sh`, which fetches what it needs, runs it and compares the result with `expected`. The estimated times are for an Intel Sapphire Rapids server. The first run also builds `../x86-run`, in a few minutes on 16 cores, and may fetch Lean. Ctrl-C goes to a process on the model, which may take minutes to handle it; `Ctrl-\` ends it at once, except Java and nginx. To start afresh, delete the example's `work`.

| Example | What runs | Steps | Minutes |
|---|---|---|---|
| `linux` | Linux 7.0 boots from reset on four processors, to a shell | 52 million | 9 |
| `kvm` | The same kernel, on one processor, boots a second Linux in a virtual machine | 48 million | 15 |
| `doom` | Doom draws 70 frames | 250 million | 15 |
| `gcc` | GCC builds a ray tracer, which then runs | 230 million | 14 |
| `java` | OpenJDK, with its JIT compilers and collector | 150 million | 11 |
| `lean` | Lean checks a proof about the model | 720 million | 50 |
| `nginx` | A web server answers over TLS 1.3 | 43 million | 3 |
| `python` | CPython with threads, SQLite and NumPy | 340 million | 17 |

## What runs on the model

- `linux` and `kvm` run on the whole machine of `../x86`: firmware, kernel and programs. The loader, the clocks and the devices are outside it. See `../x86-run/docs/BOOT.md`.
