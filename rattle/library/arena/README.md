





# arena
- **`allocate` is total.** It retries only after another thread has lowered the top, which never rises (`specs/Falling.antt`).
- **Freeing a block does nothing,** but it still takes the block from the caller, as `Allocator` says.
- **Its blocks are lent for a lifetime that it owns.** `reset` and `drop` end that lifetime, so they get every byte back, even from a box that was leaked.
```
```rattle
`arena::local::Arena` is for a single thread, and has no `from_block`. It keeps its unused bytes in a `Cell`, so it can move to another thread but isn't `Sync`.
An allocator that cuts blocks from one block of another allocator's, and takes them all back at once. Threads can share one with no lock.
arena.reset();
Code with no other allocator, such as a kernel, starts with `unsafe { Arena::from_block(start, size) }`. Its caller proves that it owns those bytes, and gives them up for good.
drop(boxed);
It doesn't grow. An empty block takes no room, so even a full arena gives one, but no contract says when `allocate` succeeds.
let boxed = Box::try_new_in(1u8, &*arena);
let Ok(mut arena) = Arena::new_in(4096, Global) else { return };
