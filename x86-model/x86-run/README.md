# Running binaries on the model

`x86-run` runs a Linux executable or script (the guest) as a process of `../x86-user`, with this machine as the outside world. It shows that the model is enough to run real programs.

    lake build
    .lake/build/bin/x86-run ../x86-user/examples/hello
    .lake/build/bin/x86-run /bin/ls -l

The last takes seconds, or up to a minute with a large locale file (set `LC_ALL=C`) or Ubuntu 26.04's `ls`. Below, `x86-run` means `.lake/build/bin/x86-run`. Without arguments it lists its options. It ends as the guest does, or with status 125 and a message if it has to stop.

It runs about a quarter of a million instructions a second on a Sapphire Rapids server. It needs a Haswell, Gracemont, Zen or later processor, over 1 GB of memory, a limit of at least 16 open files, and by default 9 GiB of address space (14 to start a child), of which 5.1 GiB are System V shared memory. Each thread that `--threads` allows takes 80 MiB of that memory, twice while a child starts, and the stack of a host thread, once more in each generation of children.

The guest may write files only in the box, a folder named by `--box`. There is none by default, and never more than one. For temporary files set `TMPDIR`, or use `--box /tmp` if the guest calls `tmpfile`. The box must not hold the runner, its libraries or links to them.

`sh check.sh` builds, boots a tiny kernel and compares a few runs with native ones.

`docs/DETAILS.md` says what the runner chooses, what the guest can reach and how a run differs from a native one.

`x86-run --boot KERNEL` boots Linux on the whole machine instead. `docs/BOOT.md` describes that mode; the rest of this file is about processes. Lean files are named by their paths in `X86Run`.

## What is proved
