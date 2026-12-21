# alloc

`Vec` and `Box`, for code that has no `std`. Such a crate lists `//library/alloc` in its `deps` and imports them, since this crate has no prelude. `std` has the same types, so [its README](../std/README.md) lists their limits.

```rattle
let mut numbers = Vec::new_in(&*arena);
let Ok(()) = numbers.try_push(7) else { return };
```

A `try_` method gives an error when its allocator is full, and any other aborts. With `Vec`'s and `Box`'s, code can prove that it never aborts for lack of heap, as `tests/programs/allowing/fallible` does. `Vec`'s `try_push`, `try_insert`, `try_extend_from_slice`, `try_extend_from_copies` and `try_resize` are additions, as are `String`'s `try_push` and `try_push_str`. `Vec::new_in` and the other collections' `try_reserve` may still abort by contract. [An `arena`](../arena/README.md) can start from a block that it is given.

`Global` has no default here, so a program that reaches it marks a static `#[global_allocator]`.

## Lemmas

The files in `specs/Lemmas/`, for other crates' proofs.

