# Contracts

A function's contract is one `spec`, which is any predicate on its run. The other clauses are sugar for one.

```rattle
fn divide(x: u8, y: u8) -> u8
    spec {
        λ run. total (λ _ _ _. no_effects) (λ _ _ y. 0 < y) run (λ _ x y result. result ≡ x / y)
            × partial (λ _ _ _. any_effects) (λ _ _ _. ⊤) run (λ _ _ y _. 0 < y)
    }
```

`partial allows pre run post` says that from `pre`, the function is safe, does only what `allows` says, and returns only with `post`. `total` adds that it ends, and `total_if ends allows pre run post` that it ends if `ends`. Each condition binds `this-call` and then the parameters, and `post` also binds the result. Under `#[track_caller]` there is one more parameter, after the written ones, which a condition binds as `_`. A condition has to be one λ that spells each parameter and the result with its own name or `_`, so reordering parameters can't change what it says. Nothing else in a spec may be called `partial`, `total` or `total_if`. A triple that `specs/` builds or exports isn't checked, and takes them by position. So does a member like `m-total_if`.

A spec is a function's whole contract, so it is refused where a mark would promise more. Under `#![total]` the function says `#[partial]`, which only cancels that. A crate with `#![never_panics]` can't have one. `limited_to` and a spec that names the other clauses, both below, are the exceptions to all three. So is a closure's spec, which replaces its crate's mark.

A caller can use each triple that is a conjunct of the spec. With several, it picks one by the ghost argument `triple`. Any other conjunct, such as `terminates run`, is proved by hand, and no caller can use it yet. `tests/programs/triples` is an example.

## Naming the other clauses

A spec of one triple may name the function's other clauses. This one says just what `#[total]` does. The form is provisional, and `tests/programs/triples/marks` is an example.

```rattle
fn half(number: u8) -> u8
    requires { 0 < number }
    ensures { result < number }
    spec {
        λ run. total_if (λ call _. bounds-end call) (λ call _. panics_only_if (bounds-panic call))
            requires run ensures
    }
```

| Name | Means |
|---|---|
| `requires`, `ensures` | All its clauses of that kind, or `⊤` if it has none. On an impl's method they are its trait's. |
| `bounds-end call` | Every method of its bounds ends |
| `bounds-panic call` | Some method of its bounds may panic |

- It has to be just `λ run.` and one `partial`, `total` or `total_if` that ends in `requires run ensures`. Anywhere else, those two names can't change what it says. It can't hold a comment or a tab, and no import may bring either name.
- Any other spec that mentions `requires` and ends in `ensures` is taken for this form, and refused. Put its last λ in parentheses, so that it doesn't end in that word.
- It replaces the crate's `#![total]` or `#![never_panics]`. Ghost parameters and starred and IO clauses still apply.
- It is refused beside the function's own mark, `total_if`, `panics_only_if` or another `spec`. Nor can it go on an unconfined `main`, an `async fn`, a closure, a trait's method, or a function with no Rattle body. On `main` or an impl of a generic method, it has to be one that a mark stands for, and `main`'s can't cancel `#![never_panics]`. Unlike a mark, one on `main` confines a crate in the dialect, as any clause there does.
- A condition is at the logic's level, so a small one needs `Lift`, as in `total_if (λ _ n. Lift (0 < n))`. `AreAlive` and `MayLockAtExit` need a `total_if` clause instead.
- `specs/Allows.antt` still applies. Where that limits the function, the spec's limit has to be `any_effects` or a `panics_only_if`.
- Only the three marks' own specs give the same goals as the marks. Any other may have goals that the matching `total_if`, `panics_only_if` or `limited_to` wouldn't.

## What a call may do

A triple's first argument says, of its arguments, when the call may do each operation. That covers its callees and the threads that it starts, whatever a static or a callback holds. `tests/programs/allowing` is an example.

```rattle
fn parse(byte: u8) -> u8
    spec { λ run. partial (λ _ _. all_but system_calls) (λ _ _. ⊤) run (λ _ _ _. ⊤) }
```

A function that has other clauses states its limit beside them. This form is provisional.

```rattle
fn len(&self) -> usize
    ensures { result ≡ length self.now }
    spec { λ run. limited_to (λ _ _. no_effects) this-clauses run }
```

`this-clauses` is what its other clauses and its crate's mark say. The spec has to be exactly this form, and AnTT checks that reading. A limit only adds to them, so in a crate that never panics, `all_but system_calls` allows no panic. Under `#![total]` its callers get no new goal, unless it writes a `total_if` or a `panics_only_if`, or has ghost parameters.

It may stand beside ghost parameters and starred clauses, and on an impl's method whose trait has those. Outside a trait's impl it may also stand beside IO clauses and `panics_only_if`. It is refused with the function's own `#[total]` or `#[never_panics]`, or rows. Nor can it go on a trait's method, an impl of a generic one, an `async fn` or a closure. `library/arena/tests/quiet` is an example.

- Panics, system calls, spawns, waits, wakes, mapping, remapping and unmapping pages, and the heap's abort can be banned. `logic/generated/src/Prelude/Allowed.antt` has the words. `panics_only_if K` allows everything else, unlike `only_if K panics`. A panic prints its text even under a ban on system calls. No limit bans a write to memory, or an atomic.
- In such a function, each call has the goal `-allowed`, that the callee does no more, unless that is `limited_to` no effects. Plain clauses and marks limit only panics.
- A bound's method does what its member `m-allows` says, so generic code can promise to do no more than its bounds. An impl's method gives that member by a spec of one triple, whose other two conditions have to compute to its trait's. It can't if the method is generic or its trait gives it a spec, and with starred clauses it needs `limited_to`.
- A foreign function's limit is assumed, for what it calls back too. It can't have `spec rows`.
- It is part of the crate's theorem. Only `main`'s is also in the program's, for system calls, panics and the heap's abort (`tests/programs/allowing/logs`). For any other function, nothing is proved of a thread that was already running, or of a new one after the call returns.

## A module's limit

A crate's `specs/Allows.antt` limits many functions at once. No other file or folder of `specs/` or `proofs/` may be named `Allows`. `specs/Lib.antt` needs `pub mod Allows`. This form is provisional.

```
from Prim.Native.String use String
from RattleDescriptions.Mode use Allowance, no_more, unrestricted
from std.List use List, [], ◌∷◌

abbrev pub allowances {𝓁} : List (String × Allowance {𝓁})
allowances = [
  ("", no_more),
  ("cell", unrestricted),
]
```

A function then does only what its bounds' methods do, at any arguments, and what the longest path that it is in allows. Its clauses and marks still say when it panics. `tests/programs/allowing/listed` is an example.

| Allowance | Adds |
|---|---|
| `no_more` | Nothing |
| `heap_aborts` | The heap's abort |
| `fallible_allocations` | Mapping, remapping and unmapping pages, waits and wakes |
| `allocations` | Both of those |
| `calls_named [ "openat", "close" ]` | `allocations`, and those rows of Linux's table, with any operands |
| `unrestricted`, or no entry | Anything. Such a line needs no function in its path, so it can free the tests. |

- A call has no new goal if its callee, and every method of every impl that it is given, has an allowance that is no larger. Otherwise it has the goal `-effects`. A call through a pointer or a `dyn`, or in a function with `limited_to`, has `-allowed`.
- The dialect's checked operators count as doing anything when they fail.
- A callee whose own limit is just `call_named` or `call_on` needs that name in the caller's list.
- A trait's generic method does what its impl's allowance and its own bounds do. Through a bound, it may do anything if no mark counts it.
- A closure has its function's or its constant's allowance, unless it has a spec or is a function's path. An inherited default has the least that includes the default's and those that it rests on, with all their calls. Its impl's entry doesn't count.
- The table passes over `main`, and any function that is foreign or `async`, or has an IO contract (even beside plain clauses), only rows, or a whole `spec` of its own or its trait's. It also passes over a generic default body with no mark, a closure in a static, the methods of a `dyn`, and an `async` block. So a limited function may return a block, but can't poll or drop it.
- Each path with a limit needs a function in it, and a type's own path can't have a limit, unless a function has that path too.
- Impls with one name differ by a count, as `impl-Name` and `impl-Name-2` do. If a line limits one of them, another that may do more needs a line of its own.
- A default body with an allowance can use only its trait's required methods and earlier defaults, as a total one can.
- A guard's `drop` has its allowance where it pays no debt. A leveled lock's triples state their own limits.
- A function marked `defines` has the limit that its declaration's crate gives it. Its own crate's table has to give it as much, even if it does IO, unless the declaration is in `global` or is limited to `no_effects`.
- No limit covers the destructor of a thread local that the call uses, which runs when its thread ends.
- Paths are as in a contract's name, with `::`. So a type's own methods are under `vec::impl-Vec-T-A`, and `vec::Vec` has only its derived ones. To limit those, name their impl, as in `vec::Vec::impl-Drop`. A function shares its path with a module, a type or a trait of its name, so a line is for both.

## The spec that each word means

| Written | Means |
|---|---|
| Nothing | `partial any_effects ⊤ run ⊤` |
| `requires { P }` and `ensures { Q }` | `partial any_effects P run Q` |
| With `panics_only_if { K }` | `partial (panics_only_if K) P run Q` |
| With `total_if { T }` | `total_if T (panics_only_if K) P run Q` |
| `#[never_panics]` | `K` is that some method of a bound may panic, so `⊥` with no bounds |
| `#[total]` | That, and `T` is that every method of its bounds ends, so `⊤` with no bounds |
| `ghost x: { X }` | `(x : X) → ..` around the whole spec |
| `requires* { A }` and `ensures* { B }` | The same triples, of `owning A B run` |
| `requires io`, `always io` and `ensures io` | Starred clauses that own the log of system calls. Beside any of them, a missing one is `⊤`, though `main` has to write its `always io`. Unlike other starred clauses, `ensures io` can name a `&mut`'s `.new`, which is its last value |

A spec in the form of the last three rows isn't read as a triple, so callers need those words.

`descriptions` turns a function's marks, with its crate's, into one of these specs, and reads that as it does a written one. Here the function has one parameter, and `P` is `λ call _. panics_only_if (bounds-panic call)`.

| Its own mark, or its crate's | After `λ run.` |
|---|---|
| Neither of these, as when `#[partial]` cancels `#![total]` | `partial (λ _ _. any_effects) requires run ensures` |
| `#[never_panics]` | `partial P requires run ensures` |
| `#[total]` | `total_if (λ call _. bounds-end call) P requires run ensures` |

The compiler still reads the mark itself to skip goals, and for `main`'s claim, a closure, a generic method, a default body, an `asm fn`, an `extern` function and a derived drop. `total_if`, `panics_only_if`, `limited_to` and `#[unconfined]` aren't desugared.

A crate's `#![total]` or `#![never_panics]` is only a default. `#![total(derives)]` is `#![total]` for all but the functions whose bodies are written, by an author or by an author's macro. A function's `total_if` replaces what it says of ending, and `panics_only_if` what it says of panics. Beside `#[partial]` and `#[never_panics]`, a `total_if` leaves that mark as it is, so a caller has no goal about panics. An `unsafe fn` with only `spec rows` has no other triple, so the default binds each row that it gives to a caller who asks for that. There needn't be one. A mark on the function itself is never replaced.

Those two clauses can name what they replace. In a `total_if`, `bounds-end` says that every method of the function's bounds ends. In a `panics_only_if`, `bounds-panic` says that one may panic, as in `panics_only_if { (n ≡ 0) ⊎ bounds-panic }`. An `async fn` and a closure have neither word, and a `spec` has them only if it names the other clauses.

A derived drop or clone is `#[total]` in any crate, if each function that it calls is, and its type isn't recursive, has no `dyn` and isn't marked `#[partial]`. A derived `Debug` is too, whatever its type's mark, which only cancels the crate's, if every method of the impls that it passes on is total, their supertraits' and associated types' included. So a private field can change what a public type's drop promises. A recursive type's derived drop can still be total: mark the type or its crate, and give its size as `NAME-impl-Drop-drop-size` in `Invariants.antt`, as `tests/programs/separate/c` does.

A starred clause doesn't know any `&mut`'s last value. So it has only `x-model` and `x-mir` for a value whose type has a lifetime, other than that of a `&T` or a `&[T]`. Any other `new` that it reaches, as through a ghost member, is an unknown constant and not the last value.

A path like `x.new` from a parameter is refused in a starred clause other than `ensures io`, a `requires`, an `always io`, a `total_if`, a `panics_only_if` and a `spec` that names the other clauses. That is a check of the text, for slips. It doesn't cover any other `spec`, a closure, a ghost field or a function from `specs/`. It also misses a `&pin mut`, and the rest of a line after any `--`, even one in a string.

## A thread's account

`partial` and `total` leave a thread's debts and its share as they were. A spec that reads or changes them uses other triples, and can't mix the two sorts, even under a quantifier.

| Triple | What it says |
|---|---|
| `partial_triple A P run Q`, `total_triple A P run Q` | `P` and `Q` bind the account first, and `Q` binds the new one last. `A` skips its place with `_`. |
| `acquiring A debt T run Q` | It returns owing `debt result`, and is total if `T`. |
| `releasing A debt run` | It pays `debt _ x ..` if its thread owes that, and is total. |

The last two are defined by the first two, in `Acquiring.antt` and `Locks.antt` of `logic/generated/src/Prelude`. They take no precondition of their own. `../proof-terms/README.md` says which changes a generated proof follows.

A `Drop` impl's `drop` may be `releasing`. A bound can't hold that triple, so it also keeps the plain contract that its marks give it, which pays no debt. The spec's goal is then `f-releasing`, which is proved by hand.

## Derived drops

The drop of an `Option`, a `Result`, a pair or a triple ends and panics just as that of what it holds does. So dropping an `Ok` asks nothing of the error's drop.

Another derived drop goes by its fields (`src/data/drops.rt`), unless its type is recursive, has a model or an `impl Owns`, or has a bound whose trait has a bound on a `type Of<X>`.

- **If a field's drop has conditions that name `self`,** they become the owner's, in place of the crate's mark. A mark on the type itself still has to hold.
- **If a field is generic,** the drop ends if either its mark or its fields say so, and may panic only if both do.
- **Its `dropped`** is the product of its generic fields' and its `&mut` fields'. It leaves out a `&'static mut` and a `&mut` inside a field that isn't generic, and says nothing if the impl has a `Copy` bound. If a generic field's drop leads back to this one, as through an `Id<Node<T>>`, it leaves out that field, and may leave out the others too.
- **If the type has an invariant,** which may make up for its fields' conditions, the drop ends and panics by its marks alone. It still has that `dropped`, unless it has a type parameter or a `pin` field, where proving that could ask something of the author.

A clause that cites one of these trusts `src/data/drops/claims.rt`, and a private field can change them.

## Words that aren't a spec

| Word | Why |
|---|---|
| `spec rows` | Its rows needn't own what the signature does, and a run always starts with that. |
| `canceled`, and an `async fn`'s `ensures` | They are about the future's methods, and not the call's run. |
| `#[unconfined]` | It is part of the signature. |
| `spec defaults` | It is a lemma about the other clauses. |

An `async fn` can't have a `spec` yet.

On `main` or a closure, a spec is exactly one `partial` or `total`. There and on a trait's method, a triple is refused if it has an operator around it, or an argument that isn't a λ or the run. Its conditions stay at their own levels, with no `Lift`, and each one's first binder stands for nothing. `main`'s requires `⊤`, allows `any_effects` or `panics_only_if ⊥`, and does no IO. `main` may have `limited_to` instead, even if it is unconfined. A closure's sees what it captures but not `after`, and the closure isn't `Unconditional`. One whose ending depends on `this-call` needs `total_if`.

An `FnOnce` closure's spec may instead be one `total_triple`, whose conditions bind the account first. Then it meets only a bound with `OnAccount`, whose function sees the triple as `F-FnOnce-call_once-rule`.

## A trait's methods

A method's clauses are its trait's, and an impl adds only when it ends and what it does. Its result's type is also the trait's, even if the impl writes `&'static str` for `&str`.

- **Starred clauses** may cite the trait's ghost members, which may be formulas. So each impl says what it owns, as in `tests/programs/allocator`. A member sees only values, so it can't cite `T-name`. An impl has to declare the method's lifetimes as its trait does. If its `Self` holds a `&mut`, that one's `new` in `self.now` is an unknown constant.
- **A `spec`** has to be a product of triples. It also says when every impl ends and what it does, so an impl's method may have no clause or mark, and the members `m-total_if` and `m-allows` mean nothing. A default method's triples can't be total, and nothing can recurse through a total one.
- **An `unsafe trait`'s ghost members** become part of any type that it bounds, so that type's `impl Owns` may cite them, as `Box` does. Each has to be a `Name`, a `Model` or a `Model → Model`. Its bound also says that `Self` outlives the call. Such a type can't yet be in that trait's own methods or an `async fn`, nor in a field at any witness but its owner's bound. A `Box<T, Global>` may still be in an `async fn` or in any field. Two bounds that each give the witness make two types.
- **`#[unconfined]`** belongs on the impl's method that needs it. Whoever names that impl is then unconfined, and generic code needn't be. A method that an impl derives or inherits is unconfined if it names such a function or impl, or if the mark follows the derive. A private field may be the reason.
- **A default body** is proved for any ghost members, so every impl may inherit it. The exception is a member with a default, if one of the method's `ensures` just applies it, as in `gives self.now result`, or is an equation between applications that has it, and no other clause or member's type mentions it. The body is then proved at that default, and an impl that gives the member has to write the method.
- **A default body may be `#[total]` or `#[never_panics]`.** It then assumes only the trait's required methods and the defaults before it, so it can't call a later one, or pass its bound on `Self` to another function. An impl that inherits it gets the marks that those methods, and its supertraits' methods, all have. If a total one has a `panics_only_if`, it still ends, but may panic. Those methods can't then call it in total code; write it in the impl for that.
- **IO clauses and triples that bind the account** are refused. A type that owns the log does IO through plain clauses.

A library trait that is marked `#[default_in_dyn]` has its default members in every `dyn` and in a generic member's own bounds, as `Drop`, `Deref`, `DerefMut` and `RangeBounds` do. So a `dyn Deref` says nothing of what it gives. That attribute is provisional. A `dyn Future` has the default members too, and so a proof can't call its `finish`. So has a `dyn fmt::Write`, but whoever calls a generic member still picks those of its own bound on that trait. If that `dyn` lists nothing else but `Drop`, `Send` and `Sync`, `write_fmt` runs on the pointer, so it counts as one that can't be opened. Only then can it hide a writer that borrows. No proof covers an upcast to it that sheds another marker, as from `dyn Write + Unpin`, or outside the dialect one from it to only markers.

The default members of `Future` say nothing of its output, so a call through a `dyn Future` has clauses that see only that type's name. What such a `dyn` promises once it is opened still sees the values.

Any `dyn` has the default members of its supertraits, and of the bounds on an associated type that it leaves open. One in a field or a trait's method has its own trait's too. So it stands only for impls that keep those defaults.

A `dyn`'s contract is part of its type's name, which can hold only a formula that binds no name (`logic/ownership/src/Formula/Carrying.antt`). So through a `dyn`, a starred clause `F` loses any part that binds one, such as `core`'s `value_in`. That part is false in a `requires*`, so the method can't be called, and gives nothing in an `ensures*`. A coercion has the goal `IsCarried F`, that nothing is lost. A caller needs that too, to pass on a ghost member's formula. In such a clause, `Self-name` is a placeholder that has no lifetime and that nobody can own. So a `dyn` of `core`'s `Allocator` needs a `'static` heap, which an arena lacks.

A method with ghost parameters or several triples keeps them, but such a `dyn` is made and called only by hand. It can't be called under a `for<'a>`, or through an opened `dyn`.

If a method is `final`, takes `self` by value or names `Self` elsewhere, that name also has each bound as a generic function would assume it (`src/code/hiding.rt`). Clauses see such a value as they see the `dyn`'s, by its model. A clone's model may differ from its original's, so nothing relates a ghost member's values at the two.

## Bounds

A clause calls the members of `T: Shape` `T-Shape`. Several bounds or associated types may want one name, such as two traits called `Shape`, or one at two sets of arguments. It goes to the bound that the item's own header writes, if there is just one, and otherwise to none. In a trait `Shape`, `Self-Shape` is always the trait itself. The others are `T-Shape-2` and so on, with the header's first. Two routes to a bound that share its members count as one. A trait that is imported under another name still goes by its own. A struct that has a type parameter's name is `type-T`. The members of `dyn`s are `dyn-Shape`, `dyn-Shape-2` and so on, in the header's order. Those names are refused if a supertrait would take one ahead of another bound. Two `dyn Shape`s share `dyn-Shape`, so they agree on each member that takes no `Self`.

It may pass `T-Shape` whole to a spec, whose parameter has the type `Shape-Members` from the trait's crate's `contracts`, with any module in front, as in `clone-Clone-Members`. std's `specs/Concurrency/Future.antt` does. A crate's own specs come before its traits, so they have to take those traits' members one at a time. So does any spec, for a trait with a bound on a `type Of<T>`.

Where two bounds lead to one trait that has ghost members or clauses, as both of `T: Hash + Eq` lead to `PartialEq`, they have one record of its members, under the first's name. A caller shows that both witnesses' methods meet it. These keep a record each:

- `Drop` and `Clone`, since a `Copy` type has two impls of them, unless they are below a trait that is shared.
- A bound on a parameter of a trait that has neither ghost members nor clauses, unless its bounds lead to a trait that has those and needs that bound too.
- A method's own bound, and one of its trait or of that trait's impl.
- A bound that a generic associated type declares, if that takes types, and one in a `where`.
- Routes whose associated types aren't known to be the same.

So a call has no proof if it meets two shared bounds with one of each. The failure is reported as a compiler bug if both routes reach one impl, at two witnesses of a trait that isn't shared. AnTT also refuses a bound whose written arguments make two bounds of the trait's generic method the same, but not an impl at those arguments. Don't rely on that refusal: it can miss such a bound, for example in a returned closure's theorem, or if the bounds name a type with a level, or one that keeps a bound's witness, such as `Box` or a type with `#[keyed_by]`.

An impl can be the first route. Under `trait Finds<K: Ord>`, the `u8: Ord` that `Q: Finds<u8>` assumes has the members of `u8`'s unnamed impl, and no name in a clause. So a call at a named impl has no proof. An earlier route, such as a `where u8: Ord` before that bound, keeps its record as `type-Ord`, since only a parameter, an associated type, a struct or an enum gives a bound its name.

That applies where the impl has no generics, and its types have no function pointer, `dyn` or ghost parameter. It doesn't apply inside a trait, or to the own bounds of a trait impl's method. Otherwise the bound keeps its record, and calling an `f<K: Ord, Q: Finds<K>>` needs a `where`, such as `where Vec<u8>: Ord`.

An associated type that a `for<'a>` bound leaves open is a function of `'a`, as a generic one is. A closure may take, return or capture one. Another bound can't name it at one of the item's own lifetimes, as `where <P as Parse<'b>>::Out: Copy` does. Write that bound with `for<'a>`. One form isn't refused, and is misstated: if a `for<..>` binds one of the type's lifetimes, as in `S: for<'a> Sink<<P as Parse<'a, 'b>>::Out>`, then `'b` is read as `'static`. A caller at another `'b` gets "compiler bug". So may a body, if that `for<..>` also binds a lifetime that the type doesn't take. AnTT refuses an impl that meets its associated type's `Fn` bound with a pointer like `fn(&u8) -> &u8`.

In `trait Part<K: Kit>`, if `Kit`'s own bounds lead back to `Part`, contracts assume nothing of that `K: Kit`. So `Part`'s methods can't name `K`'s associated types or call its methods, though any item with its own `K: Kit` can. Any other cycle, such as `trait List { type Rest: List; }`, is refused. So is an impl of `Kit` whose `Part` comes from an impl for every `K: Kit`. If an impl's `Rest` keeps growing, the theorem step may run on with no message instead.

A crate gets no theorem if a supertrait has a concrete argument whose bound has an associated type, as in `trait Sub: Parser<It>` under `trait Parser<I: Iterator>`. Give `Sub` that parameter too.

A contract doesn't assume a `Copy`, `Sync` or `Unpin` bound that is for all lifetimes, such as `for<'a> Pair<'a, T>: Copy`, unless it is on an associated type that takes only that lifetime, as `for<'a> T::Item<'a>: Copy` is. So a caller shows nothing for it, and the body can't rely on it.

## What a `dyn`'s trait may mention

Traits may mention each other's `dyn`s, or their own, if they have no clauses, ghost members, associated types or const parameters, and each such `dyn` has just the trait's own parameters, in order (`src/code/groups.rt`).

A bound on one of a trait's parameters may have associated types, as in `Parser<I: Iterator>`, if no method's signature reads that bound. A ghost member's type then can't name `I-Item`, since it would see the `dyn`'s own values.

A `dyn` promises nothing of a method whose types keep one of the witnesses that it hides, as a `View<Self>` that holds an associated type does. Its other methods are as usual.

## Lifetimes

A contract assumes each `'b: 'a` and `T: 'a` that its signature or its impl's header implies, as well as those that are written. So does a bound or a `dyn` such as `Fn(&mut Reader<'_, '_>)`, of the lifetimes that each call picks. The exceptions are a `'b: 'a` on a lifetime that a drop ignores, and one from a `&'a X<'b>` if each call of a closure picks only `'a`. The closure assumes that one when its body needs it, unless it is returned. One in a `let` also assumes it if its annotation elides both lifetimes and has the reference inside another type. An `async fn` assumes nothing from `Reader<'b>: 'a` or `&'static [&'b str]`, and no plain function does from `Reader<'b>: 'static` or its impl's `Reader<'b>: 'a`, so write the bound on `'b`. Of a method's own lifetimes, it assumes only what its trait's signature implies, and nothing if that is `async` or a bound names the longer one. An impl whose header implies a `'b: 'a` can't meet a bound that is for all of `'a`. A closure also assumes the bounds of each closure that its header mentions. In its result, it assumes what a future, an `impl Trait`, a `*mut`'s target or a named type's invariant argument implies, but not what a `&mut`'s target does. Its result implies a `T: 'a` unless the rest of its header does. A `T: 'a` says that `T`'s lifetime outlives `'a`, and its bounds hold throughout that (`src/scope/outlives.rt`). An associated type that a bound leaves open outlives whatever all of that bound's arguments do. If those have several lifetimes, a contract says so only of a type that its signature or a bound's method borrows.

The bounds of a `type Edges<'a>` hold while `'a` and the trait's `Self` last. They hold only for the call if the trait's arguments, `Self` included, have several type parameters or lifetimes that may end.

With a `where Self: 'a`, or the same for another of the trait's parameters, they are asked only at the lifetimes that this allows. A `G::Edges<'a>` in a header then implies `G: 'a`, as a `&'a G` does. Neither applies to a trait whose generic associated types have no bound but `Drop` and markers, or that has a method which takes a closure over one.

A method that returns a borrow of a `G::Guard<'a>`, through that type's bound, assumes that `'a` outlives the borrow.

A bound of a `type Part<'a>` can't fix another such type for all lifetimes if it names `'a` there, as `dyn for<'b> Lend<Item<'b> = (&'a u8, &'b u8)>` does. What relies on that bound has no proof.

A bound has a method that says `where Self: 'static` only if the header gives that of its type, and a `dyn` never has it. For a method's own bound, its trait has to write that. A caller's mark still counts the method. The exception is one that a `dyn` calls without being opened, which every bound has, so only a `'static` type can meet its trait. If the trait has a lifetime parameter, and such a method names that or an associated type, an impl can't inherit its default, so write the method in the impl.

A `drop` that at most drops its `T`, as a derived one over a `Vec<T>` does, assumes no method of `T`'s bounds but `drop`. The lifetimes in `T` may have ended by then.

## Total function pointers

A pointer's type says whether its code ends. For a parameter `step` that is `step-fn-is_total`, which a total call through it has to show is `true`. `#[total]` doesn't assume it, so the function says so in `requires` or `total_if`. `tests/programs/steps` is an example.

A function's own pointers of one type are total if it may be total itself, its `Invariants.antt` picks their contract, it calls one or a callee's clause names such a flag, and each is to a `#[total]` function with no bounds, `total_if`, `panics_only_if` or `spec`, outside its cycle, whose thread locals are known to be alive. Such a function can't also return one, or store it in a field that is declared as a pointer, since those are partial. Every pointer of one type in a header shares the flag, even one behind a reference. If two parameters have that type, neither names it. Write `the-fn-is_total` for the header's first type of pointer, and `the-fn-2-is_total` for its second.

## Total calls through a `dyn`

A `dyn`'s value says whether its code ends, so it may be stored or returned. A total call needs `CallsEnd this-call x`, and one that mustn't panic needs `CallsNeverPanic x`, which that implies. If the method's spec limits panics, that serves too, as in `tests/programs/triples/reports`. A box's drop has `DropEnds` and `DropNeverPanics`. `tests/programs/steps/gauges` is an example.

A total function's coercion gives them, if the traits have no clauses and the hidden type's methods always end and never panic. Those methods' bounds have to be met by impls, and not by the function's own bounds, and can't have generic methods. So the drop of a type that holds a `dyn` isn't promised. Nothing is promised in an `async fn` or under a lock. A call needs alive every thread local that was at the coercion, so a thread local's destructor can call only a `dyn` that it made. `CallsEnd` and `CallsNeverPanic` each cover, all at once, the methods that borrow `self` and aren't generic. They don't cover a method that takes `self` by value. Nothing is known of the value after a call that takes `&mut self`.

## A trait's generic members

- A generic method's clauses may name its own bounds' ghost members, as in `H-Hasher.write`. Those have to be data or laws, since a bound can't quantify over a predicate. So `Future` can't be such a bound yet, unless the method is a `final fn`, which is stated as a plain function is. `Drop` and the closure traits keep their defaults there, so a closure that it calls has to be `Unconditional`.
- An impl may mark it `#[total]` or `#[never_panics]`, unless the trait is unsafe. That means what it does on any function. A mark on a caller counts it among the bound's methods. It can't have a clause about either. Its default body may have a mark too; if it has none, a call through a bound may run forever or panic, and a caller's mark doesn't count the method.
- An own bound's trait may have generic methods too. It lacks any that lead back to this one, as `or` does in `fn or<P: Parser>`, so the body can't call those or pass that bound to a plain function. It gets the others with only their limits, so a call through a bound then may run forever or panic. If that trait keeps its default members, such a method's `ensures` has to be empty at those, or else a law `METHOD_weakens` takes the clause there, for one tuple of the values that it names.
- A bound like `for<'a> Sum<&'a T>` is asked at each `'a` if one of a generic method's own bounds names the trait's arguments or associated types, as it is if it leaves a type open. It can't be the own bound of a trait's method.
- A `for<'a>` bound's trait can't have a `for<'b>` bound of its own on those arguments. An example is `for<'a> Test<&'a str>`, with `trait Test<T>: Fn(&T)`. Write `Fn(&&str)`.
- A `dyn` promises nothing of a generic method, so no proof covers a call of one through it.
- The members of a bound on `type Of<T>` depend only on the AnTT type of `T`'s values, and on how they are read. That can't tell `u8` from `u16`. So a generic function's theorem covers only the impls whose members agree at such types, which is less than its source says. No other impl can be passed to it.
- A type that keeps a bound's witness may be an argument of `Of`. A path to its form at `'static` uses the same witness, and AnTT checks that. If the witness comes from a bound on another `Of<T>`, and has lifetimes, the function is refused.
- A `dyn` gives a bound on its trait's parameter or associated type, such as `type Item<'a>`, its default members, whatever the type. So a header can't have one if the trait's methods have clauses, or if the trait has a ghost member that lacks a default like `λ _. ⊤` or `λ _. None`, or whose type has the name of a bound, a supertrait or such a bound's associated type, after a dash. A `final` method's don't count, and then only a type with the default members can be in such a `dyn`.

## A returned `impl Trait`

The function is stated as if its header wrote the real type. So a clause or a caller's proof can depend on that type, and changing it changes the crate's contracts.

- **`result-Trait`** in an `ensures` is the members of the real impl, for each trait of the first `impl Trait`. It is refused if several have that name, supertraits included.
- **A closure in the real type** is stated with the headers, and has only its written clauses. Those can't name its function's ghost parameters, and its function pointers have the default contract.
- **No proof:** a trait's method that returns a generic `async fn`'s future at a type that borrows for the call; and a real type that takes another's associated type, if its lifetime comes only through a binding on an adapter or a closure, as `Map`'s `Item` does.
- **AnTT refuses two forms of `impl Future`.** One is a generic `async fn`'s future, if that has a dialect `Fn` bound or a bound whose trait has an `async` method. The other is an `async` block that captures the future of an `async fn` or of another block. For both, make that future inside a block, as in `async move { inner(f).await }`.

## A method that returns `impl Trait` or is `async`

- **With a body in its trait,** it is stated as any generic function is.
- **Without one,** its result is a generic associated type, and each impl gives its real type. If that has a future, every item that mentions the impl is stated for anything that the future may hide. So is each method of the impl, unless neither it nor its trait gives it a clause.
- **A trait's `async` method without a body** can't have a clause, and nor can any method that an impl makes `async`. An impl's marks, `total_if` and `panics_only_if` are about its future, as for any `async fn`, and a bound doesn't pass them on.
- **A `dyn` of such a trait** promises that the method returns some type, which has a `dyn Future`'s methods while the call's lifetimes last (`Awaited`, in the logic's `Generics/Hiding.antt`). It says nothing of the output.
