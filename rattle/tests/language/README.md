# Tests of the language

Most of these programs have `proved = False`, so they get no verdict. [The proof generator's README](../../compiler/proving/proof-terms/README.md) lists what proofs don't support yet.

Outside the Rust dialect, a range's bounds are preconditions. So in a crate with no proofs a bad range is undefined, and doesn't panic.

## A `dyn`'s hidden type

If a method is `final`, names `Self` again, takes it by value, or names an associated type that the `dyn` leaves open, the call gives the hidden type a name that can't be written:

```
let copy = shape.clone();                       // on the stack, at its real size
let kept: Box<dyn Shape + 'a> = Box::new(copy); // a `dyn` again
```

That type meets the `dyn`'s bounds. It exists from the call to the end of that branch or body, so it leaves only as a `dyn`.

Each call has its own, except that one body's calls by `&self` on its own immutable `&dyn` or `Box<dyn>` variable share one. So `a.eq(&a.clone())` is fine, and `a.eq(&b.clone())` is a type error. That type can also exist earlier, from any point after the variable gets its value. So `let copy = if wanted { Some(a.clone()) } else { None };` is fine too, and the stack has room for `copy` in both arms. If `a` is a `&&dyn` or a `&Box<dyn>`, `*a` is then read on the arm without the call too, so unsafe code has to keep it alive.

An `async` body has no stack to keep the type on. There a call that gives a future boxes it, as a `Pin<Box<dyn Future>>`, so an `async` method can be awaited through a `dyn`. The future has to be `Drop`, so outside the dialect its trait declares `-> impl Future<Output = T> + Drop`. Any other value of the type is an error. A constant can't make such a call. The `dyn`'s arguments have to be known by then, and hold no closure. A function with such a call is left to the baseline generator in every build, so keep hot loops out of it.
