# Rechecking a verdict

A verdict is normally checked by the compiler's own binary. `recheck.sh` checks it again with only AnTT, and then has the small backend compile the MIR that was proved. So the executable meets its claim even if the compiler that made the proofs was wrong. If you don't trust the proofs' author, or the compiler that made their caches, set `KERNEL=both`. A hostile compiler also must not be able to change this tree or AnTT, so run it in a sandbox, or recheck in a fresh checkout that is given only its caches.

1. AnTT checks the claim, from `claims/` and the crates' `specs/`.
2. The verdict's MIR is written out as modules, with search trees for the backend.
3. AnTT checks the logic, the model of x86, the backend's proof, those modules and `Result.antt`, whose `Wanted` is the statement.
4. `antt-core` checks all of that and the compiler's files again, and then a term of that type. The compiler's copies of what the claim cites have to print as those of step 1 do.
5. `../assemble.sh` runs the backend on the modules.

With `MIR` and `LISTING` set, step 2 takes the modules from a file of MIR. That shows that the proofs are of the MIR that a given front end makes, and leaves the proved part of the file in `cut.mir`.

The proof has to be for the compiler's default type depth, unless `MAX_TYPE_DEPTH` names another.

Set `KERNEL=both` for a release too. By default only the kernel that AnTT itself uses runs, so proofs or caches that were crafted against a fault in it could pass. `both` adds AnTT's proved kernel, whose theorem doesn't cover sealing.

## From source to a proved compiler

```sh
./bootstrap.sh
bazel build --define checked=off //compiler/cli/verified
bootstrap/recheck/listing.sh build/listing
bootstrap/recheck/mir.sh build/listing compiler/cli/verified > build/verified.mir
MIR=$PWD/build/verified.mir LISTING=$PWD/build/listing RUN_UNDER= \
  bootstrap/recheck/recheck.sh verified build/verified $(bootstrap/recheck/caches.sh compiler/cli/verified)
```

Each step has passed, but with other scripts in place of Bazel and `listing.sh`. These commands use no sandbox. To rule out a hostile stage, set `KERNEL=both`, set `RUN_UNDER` to a sandbox for steps 1, 4 and 5, and run step 2 in one. It has to end all of a step's processes before it returns. Even so, Cargo runs outside the sandbox on two files that stage 1 writes, `antt.shims` and `rattle.imports`. So a hostile stage 1 can have the compiler's binary include any file that you can read.
