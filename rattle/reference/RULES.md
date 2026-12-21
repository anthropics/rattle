# Some of Rattle's rules

The reference builds these in, and its source has the rest. `../tests/dialect/README.md` says what the Rust dialect changes.

## Drops

- A type is linear unless it implements `Drop`, and so is a type parameter. A linear value is never dropped. It has to be moved or taken apart, and can't be assigned over.
- `Copy` types, references and `MaybeUninit` implement `Drop`. A tuple, an array or a closure does if its contents do, and a `Box<dyn T>` if the `dyn` lists `Drop`.
- `#[derive(Drop)]` drops the fields in order. Like the other derives, it bounds each type parameter.
- `drop` takes `&mut self`, or `&pin mut self`. After its body the fields are dropped in order, except for a `ManuallyDrop`'s. An array has no fields, so core's body drops its elements.
- A written body, even `{}`, is a destructor, and nothing moves a field out of a type that has one. A pattern that only copies fields leaves the value whole.
- `fn drop(&mut self);` has no body, and is no destructor. It only drops the fields, as the derive does.
- Patterns use up an owned linear struct or enum if they list every field, borrow none and move each linear one. Moving a field out uses a struct up too, unless every field may have been put back. A test of an enum uses up each variant that it doesn't name and that has no linear field. What is left is dropped when the whole would have been. A linear value in a static, even a promoted one, never has to be used up.
- The future of an `async fn` implements `Drop` if each parameter does, unless the function is `#[linear]`.
- `do { .. } finally { .. }` runs the second block at each way out of the first. Canceling at an `await` is a way out. The second block can't jump out, return or await.
- A panic aborts, so nothing is dropped by unwinding.

## Types

- Every type has a size. There is no `Sized` or `?Sized`, so a blanket impl applies to `Self` even in a trait's default methods.
- `&[T]`, `&mut [T]`, `&dyn T`, `&mut dyn T` and `Box<dyn T>` are sugar for the library's structs `RefSlice`, `MutSlice`, `RefDyn`, `MutDyn` and `BoxDyn`. They still reborrow and coerce as references and boxes do, and a slice's methods are inherent to its struct.
- A `dyn` only names bounds. Its methods can be called through a pointer to it, but it implements none of its traits other than `Send`, `Sync` and `Unpin`. It may list several traits, and they may have generic methods.
- A tuple of over 16 fields holds the first 16, and then a tuple of the rest. Code sees that only in its size and its depth. A library's `#[long_tuples]` impl names the rest as a 17th field, and so serves every such tuple. `#[derived]` on a library's empty impl for a tuple acts as a `derive`.
- A function's name has the type of a function pointer. The compiler gives it a type of size 0.
- `MaybeNan<f32>` and `MaybeNan<f64>` take literals and operators as floats do.
- `&pin mut` is a kind of reference, and a field or a parameter may be `pin`. A pinned place can't be moved, or lent as `&mut`, unless its type is `Unpin`. An impl of `Unpin` needs that of each `pin` field. A closure can't pin a variable that it captures.
