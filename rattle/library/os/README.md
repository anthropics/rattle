# os

What needs an operating system, but no heap. That is `lock`, which `std`'s `Mutex` uses, `semaphore`, which its `RwLock` uses, and `thread_local`, which [`heap`](../heap/README.md) uses and `std` has under the same name.

## Big ideas

- **Taking a lock with a level is total, however often other threads take it.** That assumes a fair run, as the logic's README says. It isn't first come, first served, and nothing bounds how often a waiter is overtaken.
- **A thread local's destructor is total, and best effort.** `thread_local::ThreadLocal<T>` drops its value when a spawned thread ends, and a proof has to allow that any is skipped. The main thread runs none. It is open whether MIR's machine should make that choice, in place of this library.
- **`access::thread_local!` gives one an initializer and a safe `replace`.** Each declaration has the goal `drop_at_exit`: its value's drop ends and can't panic. That needs no answer if every drop that it reaches is total by default.
