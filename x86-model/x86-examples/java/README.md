









    ./run.sh
# Java
## Code that changes while it runs
## Not on the model
## What it exercises
- About 25 threads, with locked instructions, futexes and stop-the-world pauses.
- Leaving optimized code when an assumption fails (deoptimization).
- Machine code generated at run time: the bytecode interpreter, then C1 (levels 1 to 3 in the log) and C2 (level 4).
- SIGSEGV as control flow: the null pointer and the stack overflow are faults whose handler edits the saved registers.
`javac` compiles `Demo.java` natively. `-Xbatch` makes a thread wait for the compilation that it asks for, so that the checked lines do not depend on timing.
About 150 million steps, 11 minutes. `SEED=2 ./run.sh` interleaves the threads differently.
HotSpot writes code to pages that stay executable, and patches calls while other threads run them, with no `membarrier` or `mprotect` in between. So the model also has other runs of this program, as `../README.md` explains. `x86-run` does not reach them with any seed.
The checked lines stay the same natively without C1, G1, the four threads or the fault for the null pointer. The check also passed on a model that does not restore flags, vector registers or the signal mask after a handler.
The HotSpot virtual machine of OpenJDK 25.0.3 (early access) runs `Demo.java`. Four threads build and count trees while the G1 collector frees them and the two JIT compilers replace the code that the threads are running. The log of both is shown as it happens.
