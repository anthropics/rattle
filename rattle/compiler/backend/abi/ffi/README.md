# Calling C and Rust

An `extern` block declares functions that the program calls in its own process, and foreign code can call an `extern "C" fn`. The link writes [an adapter](adapters/src/plan.rt) between the two calling conventions for each.

## C

```rattle
unsafe extern "C" {
    fn strlen(text: *const c_char) -> usize;

    #[link_name = "htons"]
    safe fn swap_bytes(value: u16) -> u16;
}
```

A function is `unsafe` unless it is marked `safe`. It takes and returns:

- numbers, `bool` and `char`;
- raw pointers, references, `NonNull` and `extern "C" fn`, and an `Option` of the last three;
- `#[repr(C)]` structs with no `align`, and enums with an integer `repr`, whose fields are any of these, arrays or slices. Another crate's private fields aren't checked.
- Only as such a field: a `#[repr(transparent)]` struct around one of these. If its field is another crate's private one, it has to be a `MaybeUninit`.

The check of this list is tested, and no spec states it.

Rattle masks a `bool` that comes from foreign code, but not an enum. If the other side leaves stray high bits in one, the import's or callback's result is invalid, and an import's axiom is false. For two values, use a `bool`, or `repr(u32)`, on both sides.

A slice parameter is two of C's: its address and its length. The other side has to declare two as well, since a struct of both can be passed differently. C may pass null for an empty one, but not for a slice in a field. To call a variadic function, declare it once for each list of arguments, with a `link_name` and with the types that C promotes them to.

## Callbacks and exports

```rattle
extern "C" fn compare(a: &i32, b: &i32) -> c_int { .. }

unsafe extern "C" {
    fn qsort(all: &mut [i32], size: usize, by: extern "C" fn(&i32, &i32) -> c_int);
}

#[unsafe(no_mangle)]
pub extern "C" fn area(size: Size) -> f64 { .. }
```

An `extern "C" fn` has the same kinds of signature, and can't be generic except in lifetimes. Its name, like an import's, is a pointer of an `extern "C" fn` type, which either language can call. That is another type than `fn`, and implements no `Fn` trait. The pointer isn't equal to the one that C has for the same import or export, so neither side can recognize a function by its address. What a call passes by value can name a generic parameter only behind a pointer. To pass a closure, give C the address of a `&mut dyn FnMut`.

`#[unsafe(no_mangle)]` exports a function under its own name, and `#[unsafe(export_name = "..")]` under another. An export with the name of one of libc's functions, like `close`, replaces it with no warning. A panic ends the process, and foreign code mustn't unwind or jump past a Rattle frame, as `pthread_exit` and cancellation do.

An import can't return twice, as `setjmp` and `vfork` do. After a `fork`, only the calling thread goes on in the child. It mustn't return to Rattle code if another thread may have held a lock or been in the allocator. A child process inherits the runtime's ignored `SIGPIPE` and any signals that `Signals::new` blocked, even across an `exec`, so reset those in the child.

## Rust

```rattle
#[rust_path = "std::string"]
extern "Rust" {
    type String: Drop + Send + Sync;

    #[rust_name = "String::new"]
    fn new_text() -> String;

    #[rust_name = "String::push_str"]
    fn push(to: &mut String, more: &str);
}
```

`rust_path` names a crate or a module, and `rust_name` gives an item's path below it.

- A `type` is opaque, and Rattle holds a `Box` of it. It is `Drop`, `Send` or `Sync` only if it says so. Only its own crate's imports can take or return it.
- A parameter is a scalar or an opaque type, a `&` or `&mut` to one, a slice of scalars, or a `&str`. It can also be a raw pointer to a scalar, or an `extern "C" fn` of such pointers and scalars. For a struct by value, use `extern "C"` on both sides.
- A result is any of those but a `&mut` or a reference to an opaque type. It can also be `()` or `!`.
- A panic that leaves a function aborts the process.
- Rust's exit code doesn't run, so flush Rust's standard output before a call returns.

`rattle shims` writes a Rust function for each import, so rustc refuses a wrong name, type, marker or lifetime.

## Building

Under Bazel, a crate that has an `extern` block or calls through a C pointer names its libraries in `cc_deps` or `rust_deps`, and so does a binary above one. An empty list is enough for libc and Rust's std. The image is linked with Rust's toolchain and std even if there are only `cc_deps`, which can add a few megabytes of trusted code.

The system's tools link all the foreign code into an *image*, which is an executable. It may be static or dynamic, and position independent or not. Our linker then adds the Rattle program to it:

```sh
rattle imports --crate-name app --output imports.o OBJECTS..
cc imports.o helpers.c -o image
rattle link --unproved --crate-name app --output app --image image OBJECTS..
```

The objects may be [specialized or at O3](../../README.md#o3). For Rust, link the image with rustc, from a `#![no_main]` root that has each crate's shims. To strip a program, strip its image, since `strip` breaks the joined file. That file keeps the image's build id, so programs that share an image share an id.

libc starts the process, and each Rattle thread is a pthread. A program ends by libc's `exit`, which runs C's handlers and destructors while other threads go on and may still call foreign code. Nothing keeps two threads from calling it at once.

