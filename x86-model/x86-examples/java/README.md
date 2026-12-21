# Java

The HotSpot virtual machine of OpenJDK 25.0.3 (early access) runs `Demo.java`. Four threads build and count trees while the G1 collector frees them and the two JIT compilers replace the code that the threads are running. The log of both is shown as it happens.

    ./run.sh

About 150 million steps, 11 minutes. `SEED=2 ./run.sh` interleaves the threads differently.

## What it exercises

- Machine code generated at run time: the bytecode interpreter, then C1 (levels 1 to 3 in the log) and C2 (level 4).
- About 25 threads, with locked instructions, futexes and stop-the-world pauses.
