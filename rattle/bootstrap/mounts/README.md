# Mounts

A crate's specs normally check only with the compiler, which makes their `types` from its source. `generate.sh` writes `build/mounts`, a library for each crate, so that plain `antt` can load the ones that the backend and its proof use. It also lays out the model of x86 and its table of system calls.

| File | What it has |
|---|---|
