# The Rust dialect

In a module that has `#![dialect(Rust)]`, integer overflow, division by zero, a shift that is out of range and a bad index all panic, and a panic aborts. A cast between integers truncates, and one from a float to an integer saturates. A float may be a NaN, and types are dropped with no `derive`. The module's submodules are in the dialect too, unless one says `#![dialect(Rattle)]`.

It is sugar for ordinary Rattle. The borrow checker, MIR, the logic and the backends never see it, so its programs get ordinary verdicts. Like the rest of the front end, the desugaring is trusted. It is proved safe, but it has no spec, and only tests check what it does.

## `.rs` files

A file whose name ends in `.rs` is in the dialect with no attribute. `mod name;` finds `name.rt`, `name.rs` or `name/mod.rs`, and it is an error to have two. A crate's root may be either. In a `.rs` file, `#[path = ".."]` names a module's file or folder, inside the folder of the crate's root. What it leads to is read as `.rs`, whatever its name, and can't be `.rt`.

- **It covers that file alone.** A `.rt` submodule of it is plain Rattle, unless that has the attribute.
- **You can't write a contract, ghost code or `#![dialect(..)]` in it,** and nor can a macro. Marks such as `#[total]` count as contracts. To add one, rename the file to `.rt` and give it the attribute. Its crate's marks and its traits' clauses still apply.
- **As a root, it makes its crate unconfined.** Below a confined root it can't print, since it can't say `#[unconfined]`.
- **`ghost`, `requires`, `ensures` and `gen` are ordinary names there.** A `.rt` file can't spell such a name. `r#gen` is read as `gen`, even by `stringify!` and by a macro's rules, where another rule can then match. So it isn't a `.rt` file's `r#gen`, and a `{gen}` in that file's macro doesn't find its `r#gen` when the call is here. The rest of Rattle's syntax is still accepted.
- **Its comments and literals may hold invisible characters,** apart from those that override the text's direction. Only a comment that isn't a doc comment may hold a lone carriage return.
- **It may start with a byte order mark or a `#!` line,** which are ignored.
- **As a root, it makes `core` and `alloc` both name `std`,** if the crate depends on that. The build decides this, so `#![no_std]` changes nothing.

## Conditions

A `.rs` file can use `cfg`, `cfg_attr` and `cfg!`, and so can a macro that it calls. A `.rt` file has only `cfg(test)`, so no other condition can add or remove a contract. A contract may still name an item that one chooses, or get an argument from such a macro.

What a false `cfg` marks is [erased](../../compiler/syntax/expand/src/erase.rt) before any other pass, so it is neither checked nor proved. The exception is `test`, since [a build proves a crate both ways](../runner/README.md#tests-are-proved). The target [fixes](../../compiler/syntax/expand/src/conditions.rt) every condition but `test`, `debug_assertions` and the features, and no `target_feature` holds. A rule's `crate_features` sets the features, `debug_assertions = False` turns those off, and its verdict covers only that choice. A `debug_assert!` that is off is still checked, as a branch that isn't taken.

`env!` and `option_env!` read only what a rule's `crate_env` gives, in a file of either kind, and never the compiler's environment.

A `cfg` can't leave out a tuple's element. In a fragment that a macro parses, such as an `$e:expr`, it goes only on an item, a field, a variant or a generic parameter. A macro's rule can't write both a contract and a `cfg`. A `cfg_attr` of several attributes shifts the columns after it on its line.

There are no lints, so in any file `allow`, `deny`, `forbid` and the like are erased too.

## Older editions

A `.rs` file gets the rules of 2024, unless `--edition` or a rule's `crate_edition` names 2015, 2018 or 2021. Then the temporaries of a block's last expression are dropped after the block's variables, and an `if let`'s after its `else`, also in what any macro writes there. A `.rt` file in the dialect keeps the rules of 2024. **Name an older crate's edition,** or a lock whose guard is such a temporary is silently released earlier.

Nothing else changes with it, not even the paths of 2015, and some of the rest differs silently. A closure still captures only the fields that it uses, so the others are dropped at another time than it is. An array's or a boxed slice's `into_iter()` gives its values, an `$e:expr` matches `_` and `const { .. }`, and `panic!` always takes a format string. A closure that only panics returns `!`. `$e:expr_2021` is refused. An `async` block captures as a closure does, a `$p:pat` takes a `|`, and `c"a"` is one token. All of 2024's prelude is in scope, such as `TryInto` and `IntoFuture`, so their methods can run in place of your trait's.

## Settings

A dialect works as an edition does. Each module has one record of [settings](../../compiler/types/src/settings.rt). The crate's edition fills it in, and the module's dialect overrides some of it. Both are defined in [`options.rt`](../../compiler/resolve/src/collect/options.rt), and the passes see only the settings. Edition 2026 has them all off, and this dialect turns on those in this table.

| Setting | In the dialect | In plain Rattle | Where |
|---|---|---|---|
| `implicit_drop` | `struct S` | `#[derive(Drop)]`, unless it has an impl | `resolve/src/steps.rt` |
| | `<T: Iterator>`, `trait A`, `dyn A` | `T: Drop`, `T::Item: Drop`, `A: Drop`, `dyn A + Drop` | `resolve/src/scope/{implicit,bound}.rt` |
| | A derive that needs a written generic impl | The same bounds as a written impl | `resolve/src/resolver/bounded.rt` |
| | `struct S<R: Read>(Peekable<Lexer<R>>)` | `S` holds a witness of each of its bounds, written or implicit | `resolve/src/resolver/bounded.rt` |
| | `trait A: Iterator`, with a default method | `where Self::Item: Drop` | `resolve/src/scope/implicit.rt` |
| | In a trait, `-> impl Iterator` or `type A<'a>: Iterator` | Its `Item: Drop` | `resolve/src/scope/implicit.rt` |
| | `impl Future` with no `finish` | `fn finish(pin self) {}` | `resolve/src/steps/derive.rt` |
| `implicit_unconditional` | `<F: Fn()>`, `dyn Fn()` | `+ Unconditional`, so calling it leaves no goal | `resolve/src/scope/{implicit,bound}.rt` |
| | `step: fn(u8)` | `where fn(u8): Unconditional`, likewise | `resolve/src/scope/implicit.rt` |
| `implicit_alias_bounds` | `type A<T> = <T as Neg>::Output` | `type A<T: Neg>`, and any other bound that its type needs | `resolve/src/scope/witness.rt` |
| `implicit_twins` | `trait A: Debug` | `dyn A` implements `DynDebug`, so a pointer to it is `Debug`. So does one that adds `Send`, `Sync` or `Unpin`. Plain Rattle's traits get no such impl. | `resolve/src/scope/twins.rt` |
| `checked_operations` | `a + b`, `a[i]` | A check that aborts, and then the plain operation. A few operators call `core`. | `elaborate/src/walk/operations.rt`, `emit/arithmetic.rt` |
| | `&s[i..j]` | `s.get(i..j).unwrap()` | `elaborate/src/walk/slices.rt` |
| | `x.sqrt()`, `s.split_at(n)` | A second version of the method, with no precondition | `resolve/src/definitions/members.rt` |
| `lossy_casts` | `a as T` | A call into `core` that has no precondition | `elaborate/src/walk/operations.rt` |
| `constants_as_methods` | `const N: usize;` in a trait | `fn N() -> usize;` that only returns a constant, in every impl of that trait | `resolve/src/headers.rt` |
| `unsized_syntax` | `T: Sized`, `T: ?Sized`, `type A: ?Sized` | No bound | `resolve/src/scope/sizes.rt` |
| | `impl A for str`, `for [T]` | Methods of the reference, which come with `A` | `resolve/src/headers/impls.rt` |
| | `impl dyn A` | Methods of `&dyn A`, and of the other pointers that they take `self` in | `resolve/src/headers/impls.rt` |
| | `type Target = str`, `= [T]` | `DerefStr`, `DerefSlice` and `DerefSliceMut` | `resolve/src/headers/sizes.rt` |
| | `<[T]>::len`, `<str as A>::f` | A member of the reference, or of such an impl | `resolve/src/body/sizes.rt` |
| `loose_comparisons` | `Ord`, `a < b`, `HashMap`, `v.sort()` | `std::lang::rust`'s, which have no laws | `resolve/src/names/loose.rt` |
| `private_in_interfaces` | `struct P; pub fn f() -> P` | No error until code that can't name `P` calls `f`. Plain Rattle refuses `f`. | `resolve/src/resolver/interfaces.rt` |
| `resetting_patterns` | `(_, &x)` or `(mut a, _)`, matched against a reference | `&(_, &x)`, `&(mut a, _)` | `typeck/src/checker/patterns.rt` |
| `unconfined_by_default`, in a crate's root | A `main` with no clause | `#[unconfined]` on each function with no clause about IO, and panics that print | `resolve/src/definitions.rt` |

So in a function, no operator, cast or index leaves a goal. The exception is `j` in a receiver like `rows[i][j]`, if both index slices and the call's arguments write to `rows`. A constant or a static keeps Rattle's operators and indices, except that a static or a scalar constant may compute a NaN. In a constant that is one expression, its arithmetic's goals come with their answers, but for a shift of a `usize` or an `isize`. One that holds a tuple or another crate's type needs `const_eval` for that. `f64` is one type in both dialects, and here its arithmetic may give a NaN.

## Comparisons

Rattle's `PartialEq`, `Eq`, `PartialOrd`, `Ord` and `Hash` have laws. In the dialect those names, their derives and their operators mean `std::lang::rust`'s `LooseOrd` and so on, which have none, and may compare two types. The maps, the sets, the heap and sorting are that module's too, and are proved only safe. [`loose`](loose/src/main.rs) shows them.

- **A lawful type is loose too,** so it can't also have a loose impl that compares it with itself, unless both are derived. A loose type doesn't meet a lawful bound.
- **A loose collection is another type.** `from_native` and `into_native` convert it.
- **`HashMap::new()` and `HashSet::new()` have a fixed seed here too,** so keys that an adversary picks can make them quadratic. A program that takes such keys, like a server, has to ask for `RandomState`.
- **Collecting into a `BTreeMap` or a `BTreeSet` drops duplicates by `cmp`,** and never asks `==`.
- **A derived `partial_cmp` calls `cmp`,** if the type derives both and has no type parameter. That holds even if `PartialOrd` is in an earlier `#[derive]` than `Ord`.
- **A derived `Hash` tells variants apart by their position, as a `usize`,** whatever the enum's `repr` and discriminants.
- **A `Discriminant` prints as an `i64`,** so one of 2^63 or more shows as negative.
- **Function pointers compare by address,** and so are only loose. Two mentions of one constructor, such as `Some`, have different addresses. A constant is accepted as a pattern even if a derived `==` reaches one, so `const K: W = W(Some)` doesn't match `W(Some)`.
- **To tighten a type,** import the traits from `std::lang::rust::native`. Its derives and impls are then the lawful ones. An operator still goes through the loose trait, so call `Ord::cmp` where a proof needs the answer.

## What has no size

`str`, `[T]` and `dyn A` aren't types here either, so a `?Sized` parameter is never one of them. A `type` item can stand for a `dyn A`, but not for `str` or `[T]`.

- **A `&str` or a `&[T]` can still be passed as a `&P`,** if the function only borrows its `P: ?Sized`, and bounds it only by library traits with no associated type, but for `Any`. The reference then stands in as `P`, and it is the reference that has to meet the bounds, so `Copy`, `Clone`, `Default` and `Read` hold where they wouldn't of `str` or `[T]`, and `Send` asks for `T: Sync`. The receiver of an `impl<P: ?Sized> A for P` stands in under any bound, so it gets your impl for `&str`, and not your impl for `str`. For the same reason, a method of your impl for `&mut dyn B` or `&mut [T]` itself runs in place of its namesake in such an impl, and on such a `&mut`, one that takes `&self` runs in place of another trait's that takes `&mut self`. No code may take or print the address of a `?Sized` value, or take its size or the size of a type that may point to one. A `&P` is one word. That still shows in a closure's size, in the distance between two addresses, and in generic code that is given a `&P` and measures it.
- **A path to such a trait's method takes one too,** as `Display::fmt(text, f)` and `<str as Ord>::cmp` do, and there it may point to anything with no size. The method's result can't name the trait's types, and no impl outside the library may be for the same kind of type.
- **An impl for `str` or `[T]` meets no bound.** Only its own members can be used, by a method call or a path. Its trait has to be the crate's own, with no associated type, clause or ghost member. Its members are compared with the trait's, but for lifetimes and for types that depend on the trait's arguments or on `Self` other than by `&Self`. Supertraits and overlap aren't checked.

## Gotchas in lookup

In either dialect, a call takes the first method that fits, by Rattle's types and Rattle's library. That may not be the one that you expect, and nothing warns of it yet. A verdict is about the method that runs. To be sure of one, call it through its trait, as `Trait::name(&value)`.

- **The library's extra methods come before your trait's,** as `try_push` on a `Vec` and `close` on a `File` do. One of a library trait, such as `call`, can make yours ambiguous. So can `is` and the three downcasts on a `dyn Error`, and `error_outline` on any error. On a `Box<dyn Error>`, `downcast_mut` comes before a `&self` method of that name from your impl for any `T: Error + ?Sized`. A few, such as `destroy_empty`, have a `requires`, which only a proof checks.
- **A reference is `Drop`,** so calling your own `fn drop(self)` through one finds `Drop::drop`, and is refused.
- **Where the library lacks a usual method,** your trait's method of that name runs.
- **Where it lacks a usual impl,** lookup passes over an impl that needs it. For example, a `String` isn't `Deref` or `Index<RangeFull>`.
- **Importing `Deref` doesn't bring `DerefStr` or `DerefSlice`.** So if `S`'s target is text or a slice, `deref` on a `&S` gives that `&S`.
- **A literal takes its type from the impls that fit here,** even in a call through the trait. So where a blanket impl is passed over, the literal may get another impl's type and not `i32`.
- **`clone` and `to_owned` copy a reference** to a library type that lacks `Clone`.
- **A tuple of 13 or more fields has `Default`, `Debug`, `Hash` and the comparisons,** so lookup takes an impl that needs one of them.
- **Lookup passes over a type that isn't `Any`,** such as one that holds a function pointer, so `type_id` can give the id of its `Deref` target.
- **It also passes over a type that lacks `Send`, `Sync` or `Unpin`** only since a field is an associated type, and a pointer to a plain Rattle `dyn` that lacks `Debug` or the like.
- **`type_id` on a `&str`, a `&[T]`, a `&Path` or a `&dyn` without `Any`,** or on a slice such as `ARRAY[..]`, gives the reference's id.
- **`<&str>::len` and `<&[T]>::len` name the library's method,** even if your trait has one for the reference.
- **An impl for `Box<P>`, `Rc<P>`, `&P`, `&mut P` or a guard such as `RefMut<P>` doesn't cover a pointer to a `dyn`, text or a slice,** even with `P: ?Sized`. So another trait's method of the same name can run in its place. One for `P` itself takes the reference as `P`.
- **`Cow<'_, P>` at a parameter is a `&P` or a `P`,** so it needs `P: Clone`, where `ToOwned` isn't enough, and it doesn't cover `Cow<'_, str>`.
- **An impl without `?Sized` still applies** to a `?Sized` parameter, to a trait's `Self`, and to an associated type, such as a `Target`.
- **On a slice, a method that takes `&mut [T]` comes before the library's trait methods,** such as `cmp`. On text, one that takes `&mut str` is never found.
- **In a provided method of `trait K<T: Iterator>`, lookup passes over `impl<I: Iterator> A for S<I>` at `S<T>`,** since nothing says there that `T::Item` can be dropped. A method of what `S` dereferences to can run in its place. The same goes for other library traits with an associated type. A path, as `A::f(&s)`, is refused instead.
- **Some bounds on a nested associated type aren't assumed,** so `clone` on a reference to it copies the reference. Under `trait Show: Iterator<Item: Clone>` and `trait Sub: Show`, that goes for `T: Sub<Item = U>` and `type Row: Iterator + Sub`. It also goes for a trait's `where <Self::Row as Iterator>::Item: Clone`. Repeat the bound on the function.
- **Two routes to an impl that a type holds make two types.** With `struct S<T: IntoIterator>(T::Item)`, lookup passes over `impl<I: Iterator> S<I>` inside `impl<T: IntoIterator> S<T>`, even under `where T: Iterator`. A bound on a concrete type, such as `where u8: Copy`, is a second route to that trait, and can be one to `Drop`.
- **Lookup ignores lifetimes,** so on an `S<fn(&u8)>` it takes the method of `impl<T> S<fn(T)>`, and the call is then refused. So it is with a `dyn Fn`.
- **A `dyn A` in a bound on `A`'s own associated type or parameter is another type,** if `A` has a supertrait, which that one lacks. So under `trait A: N { type K: Takes<Box<dyn A<K = u8>>>; }` its `TypeId` differs, a trait's method can run in place of an inherent one, and an impl of `Takes` for that box is refused.
- **A `dyn` that repeats its trait's binding is another type.** Under `trait Bytes: Iterator<Item = u8>`, an impl for `Box<dyn Bytes>` doesn't cover a `Box<dyn Bytes<Item = u8>>`.
- **A `*mut T` doesn't find a method of `*const T`.**
- **An impl for a function pointer applies to some functions' names,** such as an `unsafe fn`'s.
- **A constructor has a new type each time that it is used as a value.** So on `P(Some::<u8>, Some::<u8>)`, lookup passes over `impl<T> P<T, T>`.
- **A pinned pointer's `as_mut`, `as_ref` and `set` come before your trait's,** unless that takes the pointer by value.
- **A method that takes `self: Pin<&mut Self>` or `Pin<&Self>` is found on a value that is `Unpin`.** So on a `Box<F>`, `Future::poll` comes before `F`'s own `poll`. Behind a `&mut`, the pin is reborrowed for such a call, and not moved out.
- **A `Vec`, `VecDeque`, `BinaryHeap`, `HashMap` or `HashSet` is `Unpin` for any element,** and so is its `into_iter`. So lookup takes an impl that needs that. A `LinkedList` and its `into_iter` are `Unpin` only if the element is, so lookup passes over such an impl.
- **`as_ref` and `as_mut` on a `Box`, and `as_ref` on an `Rc` or an `Arc`, are the library's own methods.** So your `impl AsRef<B> for Box<A>` is passed over, and the result can be coerced by `Deref`.
- **A `where` clause hides an impl that a type holds.** Under `where W<T>: Iterator`, an `impl<T> Holder<W<T>>` without that clause is passed over.
- **A bound doesn't hide an impl that compares two types.** Under `where A<T>: PartialOrd`, `&a < &b` calls your `impl PartialOrd<B<T>> for A<T>`, even if `b` dereferences to an `A<T>`. The same goes for `==`. And under `where A<T>: PartialOrd<T>`, `&a < &a2` takes `A`'s derive, and doesn't coerce `a2` to use the bound.
- **Two references compare by their targets if those can,** so an `impl PartialOrd<&mut A> for &A` is passed over. So is an `impl PartialOrd<&A<i32>> for &A<u8>`, in `&A(1u8) < &A(2)`.
- **If only later code shows an operand's type, it gets the other's.** So in `let f = |x, y| x < y; f(&a, &b)`, `b` can be coerced by `Deref`, which passes over your impl for the two types. The same goes for `==`. Write that operand's type.
- **An order can coerce its right operand in place of calling your impl,** if that impl's type differs from the left's only by a second route or a `dyn`'s binding, as above. And a `&dyn Tr` that has its own order coerces a `&S` to the `dyn`, even if `Tr: PartialOrd<S>`.
- **A generic call in an operator's operand can run at another type,** since a `Deref` coercion may apply to its result in place of its argument, or the reverse. One example is `&5u8 < max(&a, &b)`. In `a < &f(b)`, a number's method in `b` can also be a trait's. A call of a closure with an untyped parameter has this in a typed `let` too. Write the call's type argument, or that parameter's type.
- **The operand of `!` or `-` gets no expected type.** So a method on an untyped literal in a closure there can be a trait's, in place of the number's own. That type doesn't reach a method call there either, so a literal in it takes its default. Write the literal's type.
- **An expected type passes through an associated type that an impl for all types or a bound fixes,** as `<T as Same>::Out` under `impl<T> Same for T { type Out = T; }`, or `I::Item` under `I: Iterator<Item = T>`, and through a call of a `fn(_) -> _` or a `dyn Fn(_) -> _`. So an argument is coerced in place of the result. It doesn't reach the arguments of a trait's function whose result the impl fixes, as `K::make(x)` under `type Out = T`, or of a call whose result has an `impl Trait` beside `T`, so that result is coerced in place of the argument. Either way a generic function runs at another type. Write its type argument.
- **A `where` clause that repeats a trait's inner bound hides what that bound says of its own types,** so lookup can pass over a method that needs it.
- **A `where` clause doesn't hide an impl that a callee's signature used.** Under `where W<T>: A`, a callee's result `<W<T> as A>::Out` is that impl's type, so that type's methods are found. So it is under `T: A`, if every type is `A`.
- **A recursive call's `impl Trait` result stays hidden,** so an inherent method that needs its real type is passed over.
- **`#![no_std]` hides nothing,** so `sort` and `sqrt` still come first, and your trait's `to_string` can be ambiguous.
- **A `&mut dyn Fn(..)` that binds lifetimes is `Fn`,** so a blanket impl over `Fn` can come before your impl for it, or for a `&` or a `Box` of it. A wrapper's method that asks for `Fn` likewise comes before a trait's. On a `&mut`, a `Box` or a guard of a `dyn Fn` or `dyn FnMut` that binds lifetimes, a blanket impl over any of the call traits also comes before an `impl<T: ?Sized>` for that pointer, or your impl for a `&` of the `dyn`.
- **`std::io` has a `read` and a `write`,** so those names are ambiguous under globs of both `io` and `fs`.
- **`std::vec` has unchecked functions, such as `at` and `extend_from_own`.** `use std::vec::*` in a function hides your own of those names, so an unproved build can read out of bounds. So can a glob of `alloc::vec`, `core::slot`, `core::slice`, `std::alloc`, `std::io` or `std::os::linux`, which have such functions too. With `SliceIndex` in scope, by name or by a glob, its `index` and `get` come before your trait's, and `index` checks no bound.

## Macros

What a macro writes has the settings of the module that calls it. So a macro's arithmetic leaves no goal where the dialect calls it, and needs a proof where plain Rattle does. A macro that relies on its own dialect can write `mod m { #![dialect(Rust)] .. }`.

Macros don't record their edition, so what one writes follows its caller's. But a macro with a `|` after a `$p:pat` is taken to predate or-patterns, so each of its patterns stops at a `|`.

## What still needs a proof

- **A call to a function with a `requires`,** unless that asks only for a closure's precondition, as `spawn`'s does.
- **An override of an iterator's `count`, `last`, `nth` or `nth_back`,** which owes its trait's `ensures`. The lemmas `counts_anyhow`, `lasts_anyhow` and `skips_anyhow` in `core` answer that, but the first needs some value of `Item`. Otherwise leave the override out.
- **A claim that a function ends or never panics.** A proof learns when an integer operator panics, and what it returns.

## Why operations are rewritten after type checking

- **Inference has to see the operators first.** In `let a = 1 + 2; let b: u8 = a;`, a call to `Add::add` would leave the literals as `i32`.
- **`a += b` evaluates `b` first on numbers,** and `a` first on any other type, or if `b` is a reference.
- **`a[i].f()` borrows `a` as `f` needs,** which depends on the element's type.

## Limits

Besides [what both dialects lack](../../docs/REFERENCE.md#what-is-missing), it refuses these:

- **A path such as `<dyn A>::max` to `A`'s method,** if a library trait has a method of that name that takes `self`. For `into`, the library's method runs in its place. Write `A::max`.
- **Some moves out of a `Box`.** Moving a field empties the box, so its other fields can then be used only where that move has surely run, and not by a closure. The box itself can't be used until it is assigned, and a loop that uses what it held before can't assign it. The function can't take a raw address from its variable.
- **Some moves out of an array.** A pattern that moves one element moves them all, so the array can't be used until it is assigned. A guard can't change an array whose `rest @ ..` its arm binds.
- **`mem::discriminant` of a type parameter,** or of anything else that isn't an enum where it is called.
- **A `let` that keeps `format_args!` of a temporary.** In `let it = format_args!("{}", f());`, the result of `f` is dropped when the statement ends, so a later use of `it` is refused.
- **An `m[i][j]` whose `j` makes the slice `m` point elsewhere.**
- **Some uses of a `Box` in an index.** A box on the way is borrowed before the `j` of `m[i][j]` runs, and before the `i` of `f(&mut b.x, b.y[i])`. That index can't assign or mutably borrow a pointer that leads to the box, so give it a `let` of its own.
