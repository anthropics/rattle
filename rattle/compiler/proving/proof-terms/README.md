# Proof terms

This crate turns a function's derivation into its goals, and a proof of the function from their answers. AnTT checks that proof, so nothing here is trusted.

## What it writes

| | |
|---|---|
| `NAME-given` | What the author states: each loop's invariant and measure. A `for` needs no measure (`flow/loops/items_left.rt`). |
| `NAME-LOOP-measure-given` | The measure of a loop under a lock, in a function that needn't end. Giving `NAME-LOOP-measure` is what asks for it. |
| `NAME-LOOP-bound-given` | A number that a loop's measure starts within, so that it may read a last value. Giving `NAME-LOOP-bound` is what asks for it. |
| `NAME-needs` | What the author proves. Each goal takes a record of what is known on the way to it. |
| `NAME-LABEL-given` | The clauses of a statement that is proved by hand. Giving them for a labeled block is what asks for that. |
| `NAME-LABEL-goal` | A statement that is proved by hand, in the separation logic (`resources/hands.rt`). |
| `NAME-drop_at_exit-goal` | For a thread local's accessor, that the value's `drop` ends and doesn't panic. It has a default answer if each `drop` that it reaches is `#[total]`. |
| `NAME-lemma` | The function's theorem, from the answers. |

A definition that doesn't depend on the function is shared. The crate gets it once, from the first proof that has it. So a static that has a name is checked once (`callees/statics/shared.rt`), and so are the laws of usual types (`certificate/rows.rt`), a type's facts (`ownership/facts/reading.rt`), own bounds (`callees/bounds/own.rt`) and calls within an allowance (`callees/bounds/allowances.rt`).

An `#[unconfined]` function with clauses about IO has two contracts, and so two proofs. The one about IO has `NAME-io` in place of `NAME`.

The lemma has two halves. `logic/checker` accepts the derivation by computing, which settles ownership. It leaves goals about models, which this crate restates as the author's.

## Big ideas

1. **A value has two terms.** The checker speaks of a model, and a goal of what that decodes to. Each value carries both, and a path between them, so restating a fact is one transport (`ownership/values.rt`).
2. **A goal's record has one entry for each named step** (`certificate/known.rt`). A temporary has none: goals see its expression. If an operator makes that large, or a literal by repeating a part, it gets the entry `large_term` (`operators/large.rt`).
3. **No lemma grows with the function.** The proof is cut at each join, at each loop's head, and after a few statements (`certificate/cuts.rt`). A cut cites what it says of unchanged variables by name (`certificate/bundles.rt`), though AnTT still compares each of them. What no proof uses and no author sees is left out at the end (`certificate/unused.rt`).
4. **A join needs no invariant.** It gives a new name to each place that differs, and a sum of what each way learned (`flow/joins.rt`). A sum with deeply nested joins in it is cited by name (`flow/ways.rt`). A sum over many variants has a definition, which a proof by hand shouldn't name, since its name can change (`flow/variant_sums.rt`).
5. **A value comes with its type's facts:** that each `char` is a Unicode scalar value, each number's range, sequence's length and invariant, a vector's length and its lanes' ranges, and that a `&mut [T]` ends as long as it is (`ownership/facts.rt`). Joins and loops keep that length (`ownership/lengths.rt`). A sequence has its elements' facts too, and the length of a slice of integers, floats, `bool`s or `char`s fits an `isize`. An enum has `x-variants`, which gives each variant's fields theirs, apart from invariants. If it is recursive, has an empty variant or only one, or is inside a sequence or another enum, it waits until the code binds that part. A function that asks its author for nothing leaves the facts out. The laws behind them are proved once for a type that several parts or functions have (`ownership/facts/repeated.rt`, `shared.rt`).
6. **An `async fn` is walked once.** That gives the certificates of its four functions, and the type that they hide. Its `canceled` clause is a goal at the start and at each `await` (`futures.rt`). A loop with a bound or an iterator assumes the `total_if` of some poll, as a pair (`flow/loops/ending.rt`).
7. **Only what runs under a lock with a level has to end.** Under any lock, even in a partial function, a call has an `-ends` goal, which may assume `IsOwing`: that a held lock has a level. A callee that is partial, recursive or needs the function's own bounds has the goal `-owes_nothing` instead, and so does a loop that is given no measure (`resources/locks.rt`).
8. **A lock follows its guard.** Dropping the guard or unlocking it pays the debt, with a `-releases` goal. A join ties the debt to the guard's drop flag, or else names it `CALL-debt`. A call whose spec binds the account pays the debt of a guard that it is given, and takes its result's if that has the guard's type (`resources/swaps.rt`). A lock whose guard goes anywhere else has `CALL-owes_nothing`, which holds only if it has no level (`resources/held.rt`). So does unlocking a guard that the function has no debt for, if that has to end (`resources/unowed.rt`).
9. **No goal mentions a `dyn`'s hidden type.** Goals see its values as they see the `dyn`'s. So facts leave its scope as they leave a block, and only the lemmas inside take the type (`flow/openings.rt`). A total function shows `CallsEnd` once, as it opens the `dyn`, and each of the hidden type's methods then returns.
10. **Plain clauses owe only panics.** A call's goal `-allowed` then says that the callee's panic implies the caller's. In a function with a `spec` it says that the callee does no more than the caller may, and every call has one (`callees/calls/allowed.rt`). A boxed `dyn` that is called by value counts as doing anything.
11. **A large term that is repeated gets a `let`** (`terms/repeats.rt`). Nested impls repeat their witnesses exponentially often, as nested structs do the proofs that they are `Copy`. A wrong name can only make AnTT refuse the proof, or change a goal into another that the proof must then use. In a definition that no author reads, small terms get one too. Goals name the sums of large enums by terms' numbers (`flow/variant_sums.rt`), so where `keeps_numbers` is set, a walk must make the same terms in the same order.
12. **A call shows each impl's bounds once,** innermost first (`callees/bounds/sharing.rt`), and leaves AnTT no constraint to infer (`callees/bounds/evidence.rt`). That an impl's methods end, or don't panic, is a lemma if it is used again (`callees/bounds/lemmas.rt`), and so are bounds that several calls need, in whole or in part (`callees/bounds/reused.rt`). So its cost is about linear in how deeply they nest. It still doubles at each level of a trait with only generic methods, or of `for<'a>` bounds that leave a type open. Past about five levels, so does a trait with several supertraits.

## Where things are

Start at `builder.rt`, and then `statements.rt`. Throughout, `x` is the arena that terms are built in (`terms/expr.rt`). A walk over nested input keeps its state on the heap, mostly by `walks.rt`. Each folder of `tests/examples` is a small crate with its proofs.

| | |
|---|---|
| `handles/`, `items.rt` | The body, its derivation and the items that they name, by handles that can't be out of range. |
| `terms/` | Terms while they are built, and how they cite types. `recalled.rt`, `stated.rt` and `scopes.rt` keep what has been worked out about a type or a callee. `findings.rt` proves once what several definitions look up among the function's uses. |
| `certificate/` | The parts of a certificate besides its steps. Small ones end up inside `NAME-lemma` (`builder/merging.rt`). |
| `flow/` | Branches, tags, joins, loops and drop flags. |
| `ownership/` | Places, and the loans and values in them. |
| `callees/` | Calls, and what they need of their callees. `calls/paths.rt` has a function that is passed by name, and `calls/inherited.rt` a method that is its trait's default body. |
| `resources/` | IO, locks, starred clauses and proofs by hand. |
| `futures/` | `async fn`s. |
| `inferred/` | A closure's contract, where it is read off the body. |

## What is tested

Some facts about other passes' output are tested and not proved. If one fails, the function is refused as an internal error (`Flaw` in `terms/refusals.rt`).

## Checked operators

The dialect's `a + b` is a few statements that test and call a function that panics, in a scope of their own. They are proved with no join, and `operators/checked.rt` relies on exactly which they are. A function that restricts its panics has the goal `-allowed`, whose premise is the `panics_only_if` of `core`'s method. A word's has the terms of the plain operator's goal, as in `address_space target ≤ a + b`. A proof by hand sees the branch, so one that covers an operator needs a labeled block.

Goals see the result as they see a plain operator's. After a test they also know that operator's goal, as `add-sum.passed`. One on 128 bits is a call, so it has its method's contract instead. A truncating cast that loses nothing on any target is seen as the exact one, as a shift's unsigned amount is. `tests/examples/scalars/checked` and `results` are examples.

## A sum of lengths

A slice of a zero-sized type can have any length. For `a.len() + b.len()` on slices of anything but numbers, `Invariants.antt` gives `NAME-short_slices : Unit {0}`. Then in that function a slice's length fits an `isize` if its elements are references, or are structs, enums or tuples that hold a number or a reference (`ownership/facts/short.rt`). A `&str`, a `String` or a `Vec` doesn't count, so for those take a `&Vec`, or require the bound. `tests/examples/elements/short` is an example.

That doesn't look into an array, a slice, a type with an `impl Owns`, or another crate's hidden type, since a proof is for any layout of that. Another crate's private field counts only if it is a number or a reference itself.

## A static that holds a cell

It is shared from the start, and goals know each part that isn't in a cell. A `Mutex` in one has no level. If any value in it but a `Duration` has an invariant, the author proves those once, as `NAME-invariants {𝓁} : goals.NAME-invariants {𝓁}`. `tests/examples/constants/cells` is an example.

If it has over 65,536 scalars, a repeat that is longer than each of its other arrays and structs isn't written out. Goals then can't compute its elements, and their invariant is asked once.

No contract speaks of a value that the compiler computed. So a type `X` with an `impl Owns` can be in such a static only if it is [one integer](#a-struct-of-one-integer), or its crate's `specs/Lib.antt` exports `X-first_values`, as `library/core/specs/Lemmas/Threads/FirstValues.antt` has for atomics.

A type that hides its fields can be in another crate's static if its own crate's `specs/Lib.antt` exports `X-first_value`, the shape of what its `const fn` gives. That crate then proves the value's invariants once, as `X-first-invariants`, and the static's author owes nothing for them. `String` and the collections have one, and `tests/examples/constants/registry` is an example. The exceptions are `HashMap` and `HashSet`, so put those in an `Option` that starts as `None`. If the value holds a third crate's hidden type, its crate needs `const_eval`.

Another crate can borrow a public one, by a law that its own crate proves. Goals there don't know its value. `tests/examples/constants/counting` is an example. `Invariants.antt` can describe only its own crate's statics, and only those that no other crate can borrow.

## A struct of one integer

Such a struct with an `impl Owns` can be in any constant or static, and goals know its value. Its crate's `specs/Lib.antt` exports `X-integers`, a test of which integers it may hold, and its `definition` is the logic's `one_integer` of that. The proof computes the test on each value, so AnTT rejects it if one fails. `library/core/specs/Numbers/NonZero.antt` has such tests, and `tests/examples/constants/ports` is an example.

## Specs that change the account

A caller's `-requires` is told `HoldsDebt`: that the debt is owed, and which levels it may wait for before and after paying. If a loop with a measure puts another guard in a variable, the head owes that variable's debt, and `LOOP-preserved-debt` says that the turn does too.

A function that is `releasing`, or whose own triple binds the account, sees `CALL.account` after each call that may change it. An invariant reads `first-account` and `this-account`. `logic/checker/src/Proofs/Locking/Paying.antt` has lemmas for its goals, and `tests/examples/resources/swaps` uses them.

A closure with such a triple is proved the same way, and can only be passed as a type that is `OnAccount` (`callees/bounds/rules.rt`). A function with that bound can pass it on. One that calls it needs a proof by hand.

## Where a lock can't have a level

A plain `Mutex` has no goals. With a `Leveled` one, these have an `-owes_nothing` goal, which is false if it has a level:

- One that is taken in a function that does IO, has starred clauses or a statement by hand, or is both `async` and total.
- One whose guard is returned, or is dropped by a function with a plain contract or as part of another value. So write `guard.unlock()` for `drop(guard)`, as a note under the goal says (`resources/passed_guards.rt`).
- One that a loop takes in one turn and releases in the next, or that it releases without having taken it and then goes on. It may still replace the newest guard, if that is a variable.
- One that is held during a call that uses the function's own bounds, such as the drop of a `T`, or of an `Option<T>` that is `None`. A partial caller may pass a method that never ends, even to a total function. Move the value out, and drop it after the guard.

## What is unsupported

The compiler names the statement and the reason, and the author then proves the whole function, as `NAME-by_hand`. This list is in addition to the statements that have no rule, which `../derivation/README.md` explains, and to the types and callees that can't be stated (`terms/refusals.rt`).

The limits that we expect programs to meet most come first. Each line has a case in `tests/unsupported`, which repeats its first sentence, so add and delete the two together.

### Bounds and closures

- A closure that needs `'a: 'r` from a parameter `&'r X<'a>` at a fixed `'a`, if it is returned or becomes a `dyn` or a pointer. Let each call pick `'a` too. A closure in a `let` always counts as needing that if its annotation elides both lifetimes and has the reference inside another type, as `Option<&X<'_>>` does. Write that closure in place.
- A method that needs that bound, if its trait has `&'r Self::Item<'a>` there. Write the bound in the trait.
- Giving a bound like `K: Borrow<Q>` to a function that writes `K: 'a`, if `Q` ends before `'a`. Leave out the `K: 'a` where a reference implies it.
- A call that needs `T: 'a`, where the caller has `I: Iterator<Item = T>` and the callee only `I: Iterator`. It needs that if `I` has to outlive `'a`, or for a trait with type arguments, the last of those. Write `T: 'a`, or use `I::Item`. A generic method's own bound counts as one that fixes its types. A `#[derive(Drop)]` under `I: Iterator<Item = T>` has no proof either, if a field that takes `I` has a `drop` with no body. Write `fn drop(&mut self);` in place of the derive.
- Keeping an associated type for `'a` only because several arguments of its trait outlive that. It is fine if a bound on that type returns a borrow of `self`. Otherwise write `A::Output: 'a`.
- Giving a bound like `F: Fn(&T) -> &u8` to a trait's generic method. Write `T: 'static`.
- A trait's method that needs `T: 'a`, where both are its own and one of its bounds names `'a`. Write `T: 'static`.
- An `async` block that outlives a type parameter, even if it doesn't use it. Write `T: 'static`.
- A closure, a function's name or an `impl Trait + 'a` that outlives a borrow in its result. Some such programs read freed memory.
- Copying a type with a lifetime by a bound like `Pair<'a, T>: Copy`, unless an impl gives the same. Write `T: Copy`. It is the same for `L::At<'a>: Copy`, and for `L::At<'a>: Sync` at another lifetime.
- Keeping a bound for longer than its type is declared to live, as `spawn(|| T::run())` does. Write `T: 'static`.
- Keeping a bound like `F: Fn(T) + 'a + 'b` for its second lifetime. Write that one first.
- Passing an impl for a type that isn't `'static`, if a method that a `dyn` can call by `&self` says `where Self: 'static`. Take `self` by value.
- Calling a method that says `where Self: 'static`, on a `dyn` or a type that is `'static` only by another lifetime. It isn't enough that the header implies `'static`, as a `&'static T` parameter does. In a method's own bound, a supertrait doesn't count either. Write `T: 'static`.
- Using a `where Self: 'static` method of a bound like `for<'a> &'a T: Trait`, if the method takes `self` by value, has no receiver or has `Self` in its result. The same goes for passing that bound on as `U: Trait + 'static`. Write `&'static T: Trait` first, or alone.
- Inheriting a default that says `where Self: Weigh + 'a` and uses that bound. Make both supertraits, or write the method in the impl.
- Passing a parameter's closure as `Unconditional`, unless it has that bound too.
- The same for one in a struct's field, as in an `AssertUnwindSafe`, even with that bound.
- A closure for `map` or `filter` that needs a fact about the items. Use a `for` loop or `fold`.
- Using an impl for a bound or a `dyn`, if a method's lifetimes differ from its trait's. Write them as the trait does. A method that isn't generic can usually have more of its own.
- Two traits whose generic methods call each other through their bounds. An example is `serialize<S: Sink>` and `put<T: Serialize>`.
- Giving a bound's generic method a type that is keyed by one of the method's own bounds, if that trait keeps its default members there. `Deref` is such a trait.
- Meeting a bound like `for<'a> &'a T: Hash` by an impl, if its trait has a generic method.
- Passing on such a bound at a fixed lifetime. Write the `for<'a>` in the callee's bound too.
- Passing a `for<'a, 'b>` bound with an associated type for one that fixes just one of them. Bind both in the callee.
- An `Any` bound on `char` or on a type with arguments, such as `Option<u8>`. `&'static str` is fine.
- In a trait's method, giving a bound like `T: Lasting`, where `trait Lasting: 'static`, a type that only a `where` or an associated type bounds. Name it by a parameter, as in `I: Lasting, H: Has<Item = I>`, or make `Lasting` a supertrait.
- A total recursive call that is given an impl other than the caller's own bounds.
- A total generic method that passes on its own impl. `Iterator`'s `count` is such a method, since it has its own `where`. Write the loop in the method.
- A total method and its trait's total default body that call each other. Write both in the impl.
- In a total function, giving a bound's generic method a bound that has a generic method too.
- Passing on a closure whose captures can be dropped or cloned only at some lifetimes. An example is one that owns an `X<'static>`, with `impl Drop for X<'static>`.
- Passing `X<T>`'s impl of an `unsafe trait` with ghost members, unless `T` has such a bound too.

### Constants and statics

- A static with a cell that starts with a reference in it. A `Vec`, a `String` or another collection counts as a cell. Start with `None`, or use a `LazyLock`.
- A constant that holds a cell, if it loops or calls a function that isn't the library's. The same goes for one with a closure, a promoted borrow or a call of a trait's method. One that is private and that only statics use is fine. Write the value out, with a constant for each computed part.
- A repeat like `[const { Vec::new() }; 4]` in a function, if some value of its type owns anything. An atomic is fine, and so is `None` if it is written in place or is a constant with a value. Otherwise use `array::from_fn`.
- A `dyn` or a generic function in a static, at a pointer, a float, a `char`, a `u32`, a `usize` or an `isize`. Call the function from a closure, as in `LazyLock::new(|| Vec::new())`. The `dyn`'s impl can't be built in or have a bound between lifetimes either, nor its trait starred clauses. A closure or a function as a `dyn Fn` is fine, unless its signature has a `usize` or an `isize`.
- A raw pointer in a constant or a static. A static's `Vec` or `String` is fine, but with no cell only in its own crate.
- Using another crate's static that holds a function pointer or over 10,000 scalars. `../statements/README.md` lists the others that have no value.
- A static that points to one with a cell.
- A constant or a static with a value that its type does not allow. Unsafe code can compute one, such as a `char` that is out of range.
- A static that points to itself, or to a part of another.
- A constant or a static that holds a string from another crate's `const fn`. The same goes for a constant's pointer to a function of an indirect dependency, so depend on that crate directly.
- A static whose value has another crate's private field, if that holds a private or generic type with an invariant. It can't hold a reference other than a `&str` either. A static with a cell can hold no private type, but may use the type's `first_value`, in which only scalars vary, and which can't hold one hidden type at two generic arguments. Goals don't know such a value, so no invariant around it can depend on it.
- A string or a table of over 65,536 scalars, or of over 10,000 other elements. A repeat like `[0; 70_000]` is fine.
- A static whose type has an invariant and holds a recursive type.
- A static with a cell, if it holds a type that has an `impl Owns` and no `first_values`. A struct of one integer may have `X-integers` instead.
- A static that holds an `isize` from 2^31 up to 2^32.
- Meeting a bound by an impl with a constant whose type names a `dyn` that has ghost parameters or starred clauses.

### Calling through a `dyn`

A call *opens* a `dyn` if it needs the hidden type: the method is `final`, takes `self` by value, or names `Self` elsewhere.

- A call of a generic method through a `dyn`.
- Opening a `dyn` that has a lifetime in its arguments. An example is `dyn Source<&u8>`. A `&mut dyn Iterator`'s methods are fine.
- Opening a `dyn` whose trait has a supertrait or a bound with an argument or an associated type. An example is `trait Shape: Takes<u8> + Clone`.
- Using the future of a `dyn`'s `async` method without boxing it. An `async` body boxes it by itself.
- A call through a `dyn` while a lock with a level is held. Its `-owes_nothing` goal is false.
- A total call through a `dyn` that uses up its box, or whose caller limits its effects.
- Opening a `dyn` that borrows a local, if a later statement of that branch borrows it again for that `dyn`.
- Opening a `dyn` in a total function, if it has ghost members or a method with a `spec`.
- A call through a `dyn` in a field, if its trait has a ghost member with no default.
- A call through a `dyn` of a method with a ghost parameter.
- A call through a `dyn` with starred clauses, if it has to end or mustn't panic.
- Opening a `dyn` whose trait has a const parameter or a generic associated type.
- Opening a `dyn` that has a method with a ghost parameter or starred clauses.
- Using a method whose types depend on the impl that a `dyn` hides. An example takes a `View<Self>`, where `View` holds an associated type. Passing on the hidden type's bound, as a `final` method does, uses it.
- Using an opened `dyn`'s hidden type as `Copy`.
- Passing an opened `dyn`'s hidden type for a `Clone` bound, if its trait has ghost members.
- Passing on an opened `dyn`'s bound on its associated type, if that has clauses or outlasts the `dyn`.
- Proving a statement by hand while a `dyn` is open.
- Relating the ghost members of an opened `dyn` to those of a new one of its hidden type.
- Opening a `dyn` in code that can't be reached.

### Making a `dyn`

