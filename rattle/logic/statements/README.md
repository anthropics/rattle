# Statements

The compiler describes each function, type and crate as flat data. `../descriptions` says what a description means. This library states the goals, and links the proofs into one theorem about the program. Every side condition of the link is proved by `refl`.

## Big ideas

- **A goal lists what it uses.** It names its own MIR and contract, and only the contracts and types that its body mentions. So an edit elsewhere leaves its proof alone.
- **A contract is one spec, which is any predicate on the run.** Its triples are read off as rules for callers, and nothing later sees how they were written. The plain clauses are sugar for `partial allows requires run ensures × total allows (requires × total_if) run ensures`, and one proof serves both.
- **A triple says what its call may do.** `allows` is a predicate on the operation, which also reads the arguments. A caller picks the operations that it lets the call do, and refutes `allows` of the rest. `panics_only_if` is the `allows` that limits only panics. `../generated/tests/src/Limits/Tour.antt` has the cases.
- **Locks and handles are stated in the triple.** `partial_triple` and `total_triple` are the triples under `partial` and `total`. Their conditions also bind the thread's account, which is its debts and its shares, before the call and after it. `tests/src/Accounts/Tour.antt` has `lock`, `unlock`, `spawn` and `finish`.
- **A share is the right to start a thread that may never end.** A total `main` starts with none, so every thread of its program returns. A partial `main` may detach. So in a linked program whoever has a share can spawn freely, and needn't give one back (`SharesAreFree`).
- **A total function says which thread locals it uses.** Each is a `finds_alive` constraint, or a condition on `this-call.alive` in its `total_if`. A partial triple asks that all are alive, so only total code runs in a thread local's destructor.
- **Confinement is a mark of its own.** Only an unconfined function is given permission to exit, or to do IO that no clause describes. So an unconfined `main` can't have an `ensures`.
- **IO is system calls.** Clauses about IO read the calls that have returned, and a library says what they mean. A function lists each call that it makes, with its signature from `../linux/signatures`, and the link checks that against the host's table.
- **A trait is a record of ghost members,** which include those two conditions for each method. An impl's method has the trait's contract at the impl's members.
- **An inherited method is one more spec of its trait's default body.** The impl's crate proves it from the default's own spec, and may assume any row while it shows the default's bounds, even the new one. It can't prove one such spec from another (`InheritedGoal`, and `to_inherit` in `Linking/Crates`).
- **No contract names a measure.** The link ranks each function above its callees. Functions in a cycle share a rank, and their proofs give a size that falls.
- **Each crate does its own share of the link.** AnTT limits the steps of each check. So a crate is linked and type checked in parts, and leaves its ids sorted and its exports in a search tree. A program has only to look up each import and merge the ids (`Linking/{Staged,Headers}`). The standard library is the exception: a program uses little of it, and links only the items that its own crates reach (`Items` in `generated`).
- **Any clause can name the program's arguments,** as `arguments_in this-call.ends`, and its environment likewise. `Io/Started` keeps them under a ghost name, so no contract has to pass them on.
- **The program's theorem mentions only its MIR, its host and `main`'s clauses.** A mistake in any other description can make a proof fail, but can't make that theorem false.

## What to read

| To believe | Read, in `../descriptions` |
|---|---|
| A program's theorem | [`guarantees`](../guarantees/README.md), and `Program` for how `main`'s clauses become its claim |
| What a function's contract means | `Mode`, `Clauses`, `Callable`, `Function`, `Spec`, `Io/Owning`, `Changing`, `Locking` |
| Its other kinds of clause | `Io`, `Rows` |
| When a call through a `dyn` ends | `Generics/Ending` |
| What a type owns | `DataType`, `Variance`, `Reader`, `Tuple`, `Derived`, `Prototype`, `Pointers`, `Generics/Hiding`, `Generics/Groups` |
| A library's theorem | `Use`, `ThreadLocal`, `Crate`, and what [the logic's README](../README.md#what-to-read) lists |

`Linking/Goals` is what a proof shows. Here, `Proofs/Calls` has what it needs at a call. `tests/src/Scores` is a whole example, with a cycle of calls through a trait in two crates. `tests/src/Queue` gives a task queue plain clauses, and has the ghost steps of its proof but no MIR.

## Words

| Name | Meaning |
|---|---|
| `Account` | What a call may change of its thread: its debts and its shares |
| `Wanted` | Which of a function's triples a caller asks for |
| `Effects`, `Limit` | When a call may do each operation, and that as a function of the call and its arguments |
| `Floor` | What a caller must have: a depth, a measure, a live lifetime, a lock level and the thread locals that are alive |
| `Asked` | A triple that is asked for, in `Rows` and `Pointers` |
| `Budget` | All that a function's proof is told about its caller and the link |
| `Reach` | Whether a callee is used only partially, ranks lower, or is in the same cycle |
| `Offer` | The specs that a function exports |
