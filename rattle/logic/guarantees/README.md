# What is proved of a program

A proved program comes with one statement, `IsVerified`: its crates pass MIR's type checker, and the linked program keeps `main`'s claim. This library defines that using only MIR's semantics. So a mistake in the logic, or in any other contract, can't make it false, unless `main`'s clauses cite it. A program that runs an `asm fn`'s machine code has [`IsVerifiedWith`](../routines/README.md) in its place, which says the same with that code in the program.

## Big ideas

- **Every run is defined.** There is no undefined behavior, under any schedule, any placement of memory and any answers from the kernel.
- **A claim is a function of the program's input,** which the platform's loader adds as statics, and holds for all that it can start with. On Linux that is the arguments and environment, so reading them is no system call.
- **`always` holds at every moment.** It is about the system calls so far, so it also covers a run that aborts or never ends.
- **A system call is a request and then a reply.** Other threads may run in between, and an exit has no reply, though `always` sees its request. Most claims read only the calls that have completed, through `calls_of`.
- **`ensures` holds at the end.** Returning from `main` and exiting are held to it alike, since nobody outside can tell them apart. A call that stops the program has to be an exit: it sends nothing, and its one argument is the status.
- **No system call but `report` is special.** A claim sees each one's name, arguments, buffers and result, and says for itself what it takes `read` or `write` to mean.
- **A claim can rule out a panic,** but not running out of stack.
- **A panic shows its text by one system call, `report`,** which each platform defines. The type checker demands a panic right after it, so that is part of `IsVerified`, and not of `IsCorrect`. A claim that may panic doesn't see reports, and if it is total it assumes that they return (`apart_from_reports`). Any other claim sees every call.
- **A claim may have a limit,** which says which system calls a run may request, and whether it may abort for lack of heap. An allocation that reports failure may still fail.
- **A total claim says that the process ends,** provided that the run is fair. Any system call may block forever. The claim states its other assumptions: which calls return, and which happen only finitely often. The compiler's claims assume only that a report returns, and only if they may panic.
- **It also says that every thread returns,** even if `main`'s return didn't stop the others, unless the claim says that it detaches. So no threads deadlock. If the claim assumes that a call returns, no proof checks that the program doesn't make it wait for itself.

## Reading order

| File | What it says |
|---|---|
| `Verified` | The statement |
