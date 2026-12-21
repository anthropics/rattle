# core

The library that every crate gets: what the language needs, and whatever needs no heap. `Box` and `Vec` are in [`alloc`](../alloc/README.md). `Arc`, IO and threads are in [`std`](../std/README.md), which is above [`os`](../os/README.md) and [`heap`](../heap/README.md).

## Big ideas

- **It is ordinary Rattle.** Only `src/intrinsics.rt` and `src/operations.rt` have no bodies, and each call there becomes one operation of MIR. The second is public, and all of it is `unsafe`.
- **Unsafe code states what it owns.** A type does so in `impl Owns`, and a function in its starred clauses.
- **An `Allocator` lends each block and issues one right to free it,** for that address, size and alignment. `specs/Lemmas/Unsafe/Allocator/Safety.antt` proves what that rules out, such as a use after free. Nobody can forge a right as long as the impl keeps its ledger hidden, as the heap does. Privacy alone doesn't ensure that: a client with a constant `arena::Bump` is told what its private ledger owns, though we know no way to forge a right from that. A handle with no lifetime lends for good, so dropping it can't reclaim blocks. `reallocate` trades a block and its right for ones of another size, with the bytes that fit. By default it copies, and `allocate_zeroed` writes its zeros. Only a crate's `Allows.antt` can limit one that is inherited.

## It needs no operating system

This crate has no heap, lock or thread local, and its proof assumes no threads or mapping. Its one system call is a panic's `report`, which a platform may leave doing nothing (`logic/statements/src/Linking/Bare.antt`). It does assume atomics. Nothing links it into a kernel yet, since the only host is Linux and every crate's MIR is type-checked for that target.

## Reading a contract

This notation is `std`'s too.

| In a clause | What it is |
|---|---|
| `x.now` | What a `&` points to |
| `x.old`, `x.new` | What a `&mut` points to, and what its lender gets back |
| `total_if`, `panics_only_if` | When a call surely returns, and when it may panic |
| `spec defaults` | A proof that those two give all that `#[total]` would, so a caller that needs no more proves nothing |
| `this-call.lock_limit` | What a total call may wait for has to be below this. The heap counts as 0, a mutex as its level plus 1, and a `JoinHandle` as its level. |
| `AreAlive stages this-call` | The thread locals with these stages, such as `types.POOL-stage`, haven't been destroyed. A stage is a place in the order of destruction. The compiler infers this from a function's calls, unless its `total_if` says it. Then each call has a goal. |
| `partial_triple`, `total_triple` | In a `spec`, triples that also bind the thread's account, which has the locks that it holds, before the call and after it |
| `acquiring`, `releasing` | The usual such triples, for a function that returns holding a lock, or gives one back. They say when it is total, so it is marked `#[partial]`. |
| `requires io`, `ensures io` | A second contract, about the caller's own system calls so far: `io.old` and `io.new`. Of a `File`'s calls, those have only the ones that name a path under a claim: its `openat`, and those of `File::rename`, `File::remove` and `File::metadata_of`. `main`'s `ensures io` has just `io.log`, which has every call. |
| `always io` | It holds of `io.log` after each call that the function makes, or that is made on a file that it opens. It says nothing of a `File` that the function is handed. `std`'s specs have the two usual forms: `Own`, for a function that opens no file, and `Kept`, which outside `main` says nothing once someone else has broken it. |

Unsafe code also says what it owns.

| In a clause | What it is |
|---|---|
| `requires*`, `ensures*` | Ownership that the function takes, and gives back |
| `spec rows` | Triples written by hand, where the signature's types don't say what is owned. One that waits or allocates asks `MayAllocate` or `IsUnlimited` |
| `x-model`, `x-mir` | A value as the logic sees it, and as MIR does |
| `T-name`, `Self-mir` | The same for a type. `x-source.name` is the name of `x`'s type. |
| `T-decode ends` | The function from a model to what a plain clause sees. The result's is `result-source.decode ends`. |
| `lifetime-a` | The lifetime `'a` |
| `D-is_total` | Whether the trait object `D` promises that its methods return |

An [`impl Owns`](src/marker.rt) gives `Value`, what a contract sees; `decode`, which reads that off the value's model; and `definition`, what an owner, a `&` and a pinned place hold. It may add [ghost parameters and five optional members](../../docs/BY_HAND.md#a-type-that-owns-raw-memory). Two of those are below, and the contract reference has [`keeps_invariants` and `facts`](../../compiler/proving/statements/README.md#invariants), and [`reads_ends`](../../compiler/proving/statements/README.md#hidden-parts). One more attribute besides `#[total]`, `#[partial]` and `#[never_panics]` bears on a contract.

| Name | What it says |
|---|---|
| `agrees` | Its `decode` applies `T-decode` only to parts of its model, so a type may recur through it. That is a goal. |
| `is_elastic` | A loan inside it can escape on just one branch, as from an `Option`. Generated proofs know this only of `Box` |
| `#[unconfined]` | The function may exit and do any IO. The Rust dialect implies it. |

A proof by hand can make a `&` from its definition's `lent`, at any model for which that holds. So `lent` has to fix all that a clause sees. If nothing reads the type through a `&`, write `ffalse`: it can still be borrowed, but only from a real place.

An impl of `Copy` for a type with an `impl Owns` is a goal too, named after the impl. It is about every instance of the type. It may assume that a type argument has that same trait, if the argument is a parameter with such a bound, and it ignores any other bound. `proofs/Laws.antt` answers this crate's. A proof by hand that unfolds a type that recurs through a `Box` takes `⦃assumed : boxed-Box-agrees-Hidden⦄`.

A type with an `impl Owns` that is `Send` or `Sync`, by an impl or by its fields, has the goal `NAME-threads`: under the impl's bounds, its definition says no `fhere`, owns only `Send` types and shares only `Sync` ones. The compiler tries `hlevel by_shape`, which goes down the definition and stops at any part that doesn't compute. `NAME-threads-by_hand` takes its place. Any other type is `Send` and `Sync` whenever its fields allow, and a raw pointer always does. Every `unsafe impl` has a goal, which evaluation decides, that its bounds give what the type asks of its arguments. Only a bound on a parameter or an associated type counts, or one that comes down to those through other crates' types, as `Vec<T>: Send` does. A shared `UnsafeCell` asks that its content is `Send`.

## Arguments with no size

`str`, `[T]` and `dyn Trait` aren't types. So that `Box<str>` and `AsRef<[u8]>` can still be written, a library's struct, enum, alias or trait `G` may name other items as its forms. Its first type argument picks one, which takes its lifetimes and any later arguments.

| Attribute | On | What it says |
|---|---|---|
| `#[str_form(X)]` | `G` | `G<str>` means `X` |
| `#[slice_form(X)]` | `G` | `G<[T]>` means `X<T>` |
| `#[dyn_form(X)]` | `G` | `G<dyn Trait>` means `X<dyn Trait>` |
| `#[tail_ref_form(X, O)]` | `struct W` | `W<dyn Trait>` has no size either, and `&'a W<dyn Trait>` means `X<'a, dyn Trait>`. `O` is a struct with no parameters, or `()` if it is left out |
| `#[tail_form(X)]` | `struct G` | `G<W<dyn Trait>>` means `X<dyn Trait, W<dyn Trait>, O>` |
| `#[sized_form(X)]` | `G` | `G<T>` means `X<T>`, if no argument follows |
| `#[ref_form(X)]` | `enum Name {}` | `Name` has no size either. `&'a Name` means `X<'a>`, and `Name::f` means `X::f` |
| `#[form_in(G, X)]` | `enum Name {}` | `G<Name>` means `X` |

A trait's methods are in scope in all its forms, and the expected result picks among them. In `G::f(x)`, the first argument picks the form if it stands for `self`, and otherwise the result does. A form is an item of its own, so it needs its own copy of each of `G`'s impls.

Any crate may put `dyn_form`, `tail_form` or `tail_ref_form` on its own type, if the form is its own too. The other attributes are for the library. A pointer that owns its object keeps the table with `Table::into_raw`, and passes it to `object::size_of_hidden`, `align_of_hidden` and `drop_hidden`. [`tests/programs/owner`](../../tests/programs/owner/pointer/src/lib.rt) has one.

`Arc<Mutex<dyn Trait>>` is a pointer and its value's table, from which `src/object/tail.rt` finds the cell's layout. A cell proves that layout once, as a `Tail`, and then works behind each counted pointer.

## What isn't proved

No call through a field that is declared as a function pointer can be proved to end yet. Code that calls `Waker::wake_by_ref` can't be proved not to panic either, since a `Waker` promises nothing of its task's methods. So the future `Pause`, in [`cancel`](../../tests/programs/cancel/src/main.rt), is pending without a wake.

A function that limits its effects, as by ruling out the heap's abort, can't call those that `specs/Allows.antt` lists as `unrestricted`. They include `downcast_ref`, a `Waker`'s methods, `partition` and `unzip`. A closure isn't limited by the function that it is in, but by its own crate's `Allows.antt`.

Only integers, `NonZero`, `char`, `String` and an array that is made from a slice or a `Vec` say what `try_from` gives. An impl says what its `from` gives only if it sets `from_gives`, as those between integers and those to floats do. `into` and `try_into` say the same as the impls that they rest on.

A contract sees nothing of what a `Cell`, a `RefCell` or a `OnceCell` holds, even while it is owned. A `KeyedCell` keeps a key of its content, and has only `new`, `replace` and `into_inner`. A `KeyedOnce` is the same for threads: a contract sees the key that it was made for, and it holds only a value that suits that key.

A cell has only the loose comparisons of `lang::rust`, since no function of what a contract sees gives the answer.

The closure of a sort or a `select_nth_unstable` may have a `requires`, which has to hold of any of the slice's items, as in `collections/by_table` in `std/tests`. Either promises only a permutation, and a search only its bounds, if its closure's answer depends on a capture that a call may change.

Encoding, checking and decoding UTF-8 have contracts, which place an error and say what `utf8_chunks` yields, and so does parsing an integer or a float, though not which error it gives. So do slicing, ASCII's classes and cases, trimming, `lines`, and searching and splitting, unless the pattern is a closure. So do UTF-16 and escapes, though `escape_debug`'s doesn't say which characters past ASCII are printable. Nothing says what Unicode's cases do. A float's fewest digits have a contract, and `proofs/Numbers/Floats/ReadsBack.antt` proves that their text is read as that float. Its digits up to a given place have one too.

Of a slice's methods, `fill_with`, `is_sorted_by`, `is_sorted_by_key`, `as_ptr_range` and `Option::as_mut_slice` have no contracts. `element_offset` says only that an index is in range, and may always panic as far as a proof knows, since a plain clause can't name a type's size. For the same reason, a caller of `as_flattened` has to bound the length. A slice's last value is unknown once a part of it is lent as an array, except by `slice::chunk_at_mut`.

`array::from_mut`, `array::repeat`, `future::pending` and `poll_fn` have no contracts, so `repeat` may panic as far as a proof knows.

Ranges of integers, the iterators of slices, `Vec`, `Option`, `Result`, `bytes`, `chars` and `char_indices`, and `iter`'s adapters and sources say what they yield. So do an array's `into_iter`, a range of `char`s, and a slice's `split` family and `chunk_by`, in terms of each call of their function. A `dyn Iterator` doesn't. A count or an index is exact if the true one fits in a `usize`. An element that an adapter of `iter_mut` passes over or never reaches isn't known to be unchanged.

`find`, `find_map`, `position`, `rposition`, `any`, `all`, the folds from the front, `for_each`, `reduce`, `min`, `max`, their `_by` and `_by_key` forms, the comparisons such as `cmp` and `eq`, the `is_sorted` family and `collect` end if the iterator's `remaining` is finite, as `library/core/tests/total_loops` shows. A container with a hidden field has to say that it is, as `library/core/tests/total_loops/own` does. Only these set it: ranges of integers, `chars`, `char_indices`, `bytes`, `lines`, `utf8_chunks`, the `split` and `matches` families of text (by a pattern, only from the end that `next` takes), a `char`'s escapes and cases, `empty`, `once`, `once_with`, `repeat_n`, `splice`, the `drain` of a `Vec`, a `String` or a heap, `pairs_mut`, `windows`, `array_windows`, a slice's chunks, `split` family and `chunk_by`, the plain iterators of slices, arrays, `Option` and `Vec`, those of maps and sets that don't lend, a B-tree's `range`, `range_mut` and `iter_mut`, the sets' `union` family, those of a `VecDeque`, a path and `env`, and a linked list's `iter`, `iter_mut` and `into_iter`. Of the adapters, `map`, `filter`, `filter_map`, `enumerate`, `chain`, `zip`, `take`, `skip`, `step_by`, `take_while`, `skip_while`, `map_while`, `scan`, `inspect`, `fuse`, `peekable`, `rev`, `copied`, `cloned`, `by_ref` and a `Box` keep it, and `take` sets it for an endless source too. `flatten` keeps it for items that are options or results, and for an `Option` of a slice, an array, a `Vec` or an iterator, if each `next` always ends. But `chain`, `zip`, `take`, `skip`, `step_by`, `fuse`, `peekable`, `rev` and a `Box` may not follow a `filter` or `filter_map`, and `rev` may not follow a `zip`. `collect` also needs its collection's `start_collecting`, which a B-tree and a heap lack. The other methods that loop, such as `partition` and `rfold`, aren't proved to end, nor are the default `count` and `last`, which may also panic by their contracts. `reduce(|_, item| item)` ends where `last` isn't known to. `count` ends on a `filter`, `filter_map`, `map` or `take_while`, which have their own, and so does `nth` on a `filter`.

`count` ends on `lines`, `chars`, `char_indices`, `bytes`, the `split` and `matches` families of text, `windows`, chunks, the plain iterators of slices, arrays, `Option` and `Vec`, the `drain` of a `Vec` or a `VecDeque`, the `iter` and `into_iter` of a `VecDeque` or a linked list, a map's or a set's `iter`, `keys` and `values`, and a hash map's `into_iter`.

`nth` and `nth_back` end, and don't panic, wherever every step is marked that way. A mark on a generic function counts them among its bound's methods, so give an override the marks that `next` has.

The methods that run an iterator say what they return (`sum` and `product` for integers and for options and results of them, `sum` for `Duration`s, `partition` and `unzip` by `Extend::extend_one`, which `Vec`, `VecDeque`, `LinkedList`, `BinaryHeap`, `PathBuf`, `String`, maps, sets and pairs of them describe), but for the trait's `extend`, which says only what holds for any items, and `runs_keep` in `specs/Lemmas/Traits/Iterator.antt` proves a claim about a fold or a search from an invariant, as for a loop. `specs/Lemmas/Traits/Listing.antt` gives the result as a function of the list, as `library/core/tests/sequences/folds` shows. They don't say what their closure ends as, or where one that takes `by_ref()` leaves the iterator. Only a `Vec`, a `VecDeque`, a `LinkedList`, a `String`, a `PathBuf`, a hash map or set, and an `Option`, a `Result` or a pair of them say what they collect. `sum` and `product` say when they end or panic only for integers. Nothing says what `size_hint` gives, or a direct call of `from_iter`, `Sum::sum` or `Product::product`.

`mem/unproved.rt` has no contracts or proofs, so a program that reaches it gets no verdict. It has `MaybeUninit`'s `zeroed` and `assume_init_read`, and `ManuallyDrop`'s `take` and `drop`. The same goes for the `unproved` modules of `object` and `any::outline`, for a slice's `align_to`, and for a function that uses `offset_of!`, unless it is proved by hand.

A pointer's `align_offset` doesn't say what it gives, and nor does a `Cell`'s `as_ptr`.

A derived `Drop` shows what its generic and `&mut` fields do, unless its type is recursive or has a model or an invariant.

A proof can't learn from `SupportedLaneCount` that a count is from 1 to 64. So code that is generic in its lanes has to require that, or some methods, such as a mask's `any`, may panic.

No contract rules out a waker that does nothing.

## Where things are

| Folder | What it has |
|---|---|
| `src/` | The code and its contracts |
| `specs/` | The definitions that contracts name. `Lib.antt` lists them in reading order. |
| `specs/Lemmas/` | Lemmas that other crates' proofs use |
| `proofs/` | The proofs, in a folder for each group of modules |

A crate's `default_tactic` is `auto` or one of the sets that add to it.

| Set | Where | What it adds |
|---|---|---|
| `with_powers` | `specs/Lemmas/Auto.antt` | Powers of two, and `1 << n` |
| `with_exact_clones` | the same | Clones in generic code that requires `IsEquality` |
| `with_lists` | the same | `==` on lists and text, a permutation's length, `fill`, `resize`, `vec![x; n]` and trimming |
| `with_elements` | the same | `with_lists`, a `pop` after a `push`, and that an index or a `get` is the list's `get_or` |
| `with_iterators` | `alloc`'s `specs/Lemmas/Collecting.antt` | What `collect`, `extend` and `count` give, but for `take` and `skip`. For what a closure computes, list `maps_by` or `keeps_by` too. If that depends on a capture, cite `drains_map` or `drains_filter`, which take the closure's invariant |
| `with_maps` | `std`'s `specs/Lemmas/Lookups.antt` | `with_lists`, and look-ups with the default hasher |

`iterators/collected` and `porting/cited` in `std/tests` use them. The second cites others by name: `first_is_least` after a sort, `spelled_out` for an array, `utf8_of_ascii` after `is_ascii`, and `few_digits` for a number's text. `specs/Text/Characters.antt` has the function from bytes to characters. No set turns `position`, `any`, `all`, `find` or a closure that captures into a fact about the list, but `specs/Lemmas/Traits/Listing.antt` does in a line, as in `iterators/listed` in `std/tests`.

## Rules and limits

- A type is linear unless it has `Drop`. A clause of `drop(&mut self)` covers dropping the fields too, and its `self` is the value. `Drop` has a second method, which answers `needs_drop`. Only the library names it, and each bound `Drop` lists it after `drop`.

