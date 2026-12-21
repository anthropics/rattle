# arena

An allocator that cuts blocks from one block of another allocator's, and takes them all back at once. Threads can share one with no lock.

```rattle
let Ok(mut arena) = Arena::new_in(4096, Global) else { return };
let boxed = Box::try_new_in(1u8, &*arena);
drop(boxed);
arena.reset();
```
