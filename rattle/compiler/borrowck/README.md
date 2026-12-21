# The borrow checker

It checks one typed body's moves, mutability, loans and lifetimes, and changes nothing. It isn't trusted: a mistake here costs a good program or a missing proof, never a false theorem. `specs/` has the rules, which the code isn't proved to follow, and `src/lib.rt` the interface.

## Big ideas

1. **A borrow may be returned on one path and end on another.** Each loan is first checked as if every flow held at every step, which is fast. Only a loan that fails is followed path by path.
2. **One walk checks moves, and another turns the body into steps, flows and loans.** The other analyses read only those.
3. **A type's lifetimes are a flat list,** so subtyping is a zip. Every bound comes with its witness, so there is no trait solving, and a witness that holds at any lifetimes is skipped. One for a `for<..>` is checked once, and renamed for each use (`src/witnesses/general.rt`). A part that repeats in a witness is read once for each list of origins that it is asked of, also where an item stores the witness (`src/witnesses/stored.rt`). A chain of calls reuses what the earlier calls' witnesses showed, and the body is walked again without that unless it passes at once (`src/witnesses/kept.rt`).
4. **Work is in proportion to the borrows.** The second walk ignores what can neither hold a loan nor be lent, liveness is computed only for what holds a loan, and the state for moves covers only what is in scope. Loans that flow to many origins share one search (`src/loans/wide.rt`), and a long search stops if its loan is alive at no step that conflicts with it (`src/loans/threats.rt`). A trait's lifetime bounds on its associated types are read when the body names one (`src/witnesses/promises.rt`).
5. **A closure is checked before the function that makes it,** and passes up what it needs of its own type's lifetimes. A bound that its maker can't name is replaced by a stronger one (`src/closures/stronger.rt`). What has to outlive a lifetime that it binds is asked to be `'static`, or to outlive a lifetime that its parameters imply lasts longer.
6. **A function that returns an `impl Trait` is usually walked once.** The walk that chooses the real type's lifetimes also does the check, if it can show that the choice would pass (`src/signature/returned.rt`). Where many lifetimes are to be chosen, their searches go by classes of equal origins (`src/regions/open.rt`).
7. **Nothing recurses.** Walks keep their stacks on the heap, and the functions that read types and witnesses are the steps of one machine (`src/regions/terms.rt`). The simple cases skip it, in loops of their own.

## Corner cases

It is strict about these:

- Equal parts of one witness share their lifetimes, if each would have over 2,048.
- A value that can't be dropped has to be moved, and a local that a borrow has pinned can't be, unless its type is `Unpin`.
- A `for<'a>` ranges only over the lifetimes at which its types are well formed. What they need to outlive `'a` is invariant, as `T` is in `fn(&T)` and `fn(&[T])`. In a field's type, so is every other argument of a struct that has `'a`.
- A function that becomes a pointer has to get each bound that its signature implies from the same place in the pointer's type, if the result rests on it.
- A value keeps its type's `for<..>`, and the order of the lifetimes there. So an `fn(&u8)` isn't an `fn(&'static u8)` or an `fn(A)`, and the same holds of a `dyn Fn`. A function's name or a closure coerces to any of them.
- A variable that is used later keeps all of its borrows alive, and one that is dropped later keeps those that its type's drop may use, even in a field that has been moved out.
- A function's name that becomes a `dyn` at once, as in `Box::new(f)`, is a pointer. So the `dyn` can't outlive a lifetime that the pointer doesn't bind, such as one that is only in its result. A closure that calls it avoids that.
- A two-phase borrow uses its variable again after the other arguments, so all of that variable's borrows last until then.
- Of a returned `impl Trait + 'a + 'b`, callers can use only the first lifetime, and its own function neither.
- A bound on an associated type brings its trait's lifetime bounds and its supertraits', but not those on that trait's own associated types if a binding fixes them.
- An associated type in a signature that is left as written, though an impl gives its value, is invariant in that value's lifetimes.
- A signature implies no bound on the other arguments of a returned `impl Trait + 'a`, as a caller may meet that by `'a`.
- A `&'a [I::Item]` parameter doesn't give `I::Item: 'a` to the impls of a returned `impl Trait`, nor does a `Vec<&'a I::Item>` field to a derive or a method. Write that bound on the function, on the struct for a derive, or on the method's impl.
- If a returned `impl Trait` could hide either of two unrelated lifetimes, it takes the first that is declared, unless it has its own `+ 'a`.
- An associated type that a returned `impl Trait` leaves open isn't known to be `'static`, even if its trait says so. If that is by `Any`, write `impl Trait<Item = impl Any>`.
- Under `T: Trait<A = <T as Trait>::B>`, `T: 'a` doesn't give `T::B: 'a`.
- Each use of an impl has to show that its header is well formed, which its methods then assume. An `async fn` has to show that of its own output.
- A `Kept<I::Item>`, for `struct Kept<T: 'static>`, doesn't imply `I::Item: 'static` from a header in a closure or an inherent impl, nor for a nested or generic associated type. A struct's `where I::Item: 'static` is never implied. So write that bound.
- A struct or an enum with a `&'a I::Item` or a `&'a mut I::Item` inside a `dyn`, a cell or a function pointer can't drop that field, and gets "a generic type may not live long enough" at its first word. Write `where I::Item: 'a` on it, and on a free function that takes it.
- An impl has to show the lifetime bounds of each trait that bounds one of its associated types, even if that trait's impl did.
- A derived impl, or that of a returned `impl Trait`, has to meet its supertraits and its trait's other bounds as a written one does.
