# A proof by hand

Code that follows a raw pointer is proved by hand in separation logic, as is [some safe code](../compiler/proving/derivation/README.md#when-you-prove-by-hand). A script steps through the function's MIR, the compiler's intermediate code, and tracks the memory that it owns. This page assumes [the guide](GUIDE.md) and some AnTT.

[This program](../tests/programs/operations/src/main.rt) writes a byte through one pointer, and reads it through another. Each function that it calls is [one operation of MIR](../library/core/src/operations.rt).

```rattle
fn main() -> u8
    ensures { result ≡ 7 }
{
    let mut byte: u8 = 0;
    let start = &raw mut byte;
    unsafe {
        let address = addr(start);
        store(with_addr(start, address), 7);
        load(start)
    }
}
```

## Assertions and formulas

An assertion says what you own, and `P ∗ Q` owns both, separately. The entailment `P ⊢ Q` trades `P` for `Q`, and may forget part of it. `itself` proves `P ⊢ P`, `a ⨾ b` chains two entailments, and `mono a b` applies one to each side of a `∗`.

| Assertion | What it owns |
|---|---|
| `room c p` | A place at `p` for the MIR type `c`, which needn't hold a value |
| `points c q p v` | The share `q` of such a place, which holds `v`. Any share can read, and only `whole` can write. |
| `raw_bytes p n` | `n` bytes at `p` |
| `own T m v` | All that the value `v` of the source type `T` owns. Clauses see its model `m`, decoded. |
| `place T m p` | A place at `p` that holds such a value, and all that the value owns |
| `shared T κ m p` | What a `&'κ T` to `p` has. It can be copied. |
| `alive τ` | A token, which keeps the lifetime `τ.lifetime` from ending |
| `observed λ π. P` | A fact about the last values `π` of `&mut`s. A plain clause is one. |

A [formula](../logic/ownership/src/Formula.antt) is an assertion as data, so that a contract or an invariant can store it. A starred clause is one, as in `requires* { specs.bytes_at target (specs.size_of T-name) }`. `mean` turns a formula into an assertion, and its `⋆` into `∗`. [`core` has those for raw memory](../library/core/specs/Unsafe/Memory.antt).

## The goal

`goals.f` says that `f`'s MIR, `src.f`, meets its contract in any program that has what it uses. If `proofs/Lib.antt` exports a proof of that as `f-by_hand`, it replaces the compiler's, unless `f` has a `prove!`. Here is [the program's](../tests/programs/operations/proofs/Lib.antt), without its imports. Its file's header is `mod proofs {𝓁} ⦃this_target : ThisTarget⦄ where`, which binds the level since some of those imports take it.

```antt
mod _ ⦃R : Resources⦄ ⦃S : Setting⦄ where
  pub main-by_hand : goals.main
  main-by_hand G B x uses _ _ =
      implementing src.main [] (goal_contract main-contract none B x)
        (known_by G B.callees goals.main-uses uses) refl refl
        λ _ _ _ _ _. do
          _ ← reserving "byte" "storage" refl
          is_place ← learn [ "byte" ] (room_place _ _)
          storing "byte" refl itself
          addressing refl is_place
          past_copies refl
          assigning refl
          past_copies refl
          assigning refl
          storing "byte" refl (points_room _ _ _)
          past_copies refl
          loading _ _ "byte" refl itself
          releasing "byte" "storage" refl (mono (points_room _ _ _) itself)
          returning refl
          leaving [] refl (Written.plain_result G (Ty.int u8) _ (Value.int u8 (pos 7)) λ _. refl)
```

- `G` is what every proof is given, `B` is what the caller wants, such as whether the call has to end, and `x` has the generic arguments.
- `uses` says that the program has each type, callee and fact in `goals.f-uses`.
- The next, `met` below, says that the function's bounds are met and its thread locals are alive. The last gives any permission to be unconfined.

`implementing` enters the body, and its `[]` lists the generic arguments' MIR types. The `λ` binds what the caller picks, such as the arguments, then a token for the call's lifetime, the thread, and a fact about each of those two.

Most calls, and effects such as mapping pages, need to know what the caller allows. Two other entries bind that first. `implementing_listed` is for a function that [`specs/Allows.antt` limits](../compiler/proving/statements/README.md#a-modules-limit), such as [a global allocator's](../library/bump/proofs/Methods.antt). `implementing_plain` is for one whose contract limits only its panics.

## The script

A script holds assertions by name. It starts with `"pre"`, the precondition. It also has `"alive"` and `"thread"`, which calls borrow and `leaving` gives back.

Each step proves the next [statement](../logic/semantics/language/src/Syntax.antt). Its `refl` has AnTT compute the operands from what is known of the locals. As you write, `bazel run //PACKAGE:NAME.dev -- --only PREFIX` rechecks just the functions so named, and those that they use.

| Source | MIR | Step |
|---|---|---|
| `let mut byte` | `with_storage`, since its address is taken | `reserving` gives `"byte"`, a `room`, and `"storage"`, the right to free it. |
| `= 0` | `store` | `storing` turns that `room` into `points`. |
| `&raw mut byte` | `address_of` | `addressing` needs to know that the place is aligned, and so on. `learn` got that from the `room`. |
| `addr`, `with_addr` | `assign` | `assigning` computes each. The second gives `start` again. |
| `store` | `store` | `storing` needs a `room`, so `points_room` forgets the 0. |
| `load` | `load` | `loading` reads the 7 from `"byte"`. |
| The end of `byte`'s scope | The end of `with_storage` | `releasing` gives up `"byte"` and `"storage"`. |
| The result | `return` | `returning` finds the value. Then `leaving` proves the postcondition from the names that it lists, and here `λ _. refl` shows that 7 is 7. |

MIR copies values to temporaries, and `past_copies` runs up to 16 copies that come next. Constants count, such as the `unit` that a call of `store` gives. Sequences, blocks and exits need no step. These are the other common ones:

| For | Step |
|---|---|
| An operator that may be undefined | `computing`, with a proof that it isn't, such as `usize_result`, `usize_difference` or `in_range_if` |
| `&mut *p`, where you don't own the place | `addressing_part`, with a proof that `p` isn't null |
| `cond` | `branching`, or `deciding` if you know the condition. `branching` takes the true path's script, and the rest of the block is the false path's. |
| `switch` | `taking_each_arm`, or `switching` if you know the number |
| Proving what follows a branch once | `joining` with an `Invariant`, and `arriving` on each path |
| `loop` | `looping` with an `Invariant`, and `repeating` at the end of a turn |
| `call` | `calling_at`, below, or `invoking`, which needs no `CanCall` |
| An allocator's operations | `performing` and then `receiving` to map pages, `on_word` for `operations::atomic_*`, `finding_static`, `finding_thread_local` and `copying_bytes` |
| Changing what you hold | `have [ ins ] [ outs ]` with an entailment, `update` with a ghost step, or `obtain` to open an `exists` |

An `Invariant` names the locals that change by their numbers in the MIR. [This one](../tests/programs/by_hand/scan) is for a scan by `*start.add(index)`, where `index` is local 4. Its `size` has to shrink even in partial code, unless you use [`looping_freely`](../tests/programs/queue/tasks/proofs/Work.antt).

```antt
let scanned : Invariant = record {
  Ghost = (index : ℕ) × index ≤ count × NoZeroBefore bytes index;
  locals = λ z. [ (4, a_usize z.0) ];
  holds = λ _. shared_places byte.name κ start models;
  size = λ z. count - z.0;
}
z ← looping scanned (0, omega, λ _ below. absurd omega) [ "slice" ] "slice" refl itself
```

A branch's fact is about MIR's values, and `grind` reads it, as in `let below : index < count = grind`.

## Reading a goal

End an unfinished script with `?`, and the error prints the goal there, as one long line. Skip its list of `uses`, and find `post = ..`. After that come the named assertions, which at first show as `after_call τ t "pre" ..`, and then each local's number, type and value. The MIR that is left starts at `about (to_run`, so a `?` as the first step lists the whole body. Its `uses` have the names of its callees' contracts. After an `update`, that list and `post` may show twice before the names, and in a loop the list shows again after the MIR.

## Arguments and clauses

[`there_and_back(target, value)`](../library/core/tests/unaligned/pointers/src/lib.rt) writes `value` to the bytes that its `requires*` owns, and reads it back. [Its proof](../library/core/tests/unaligned/pointers/proofs/Lib.antt) starts like this, with `g` for the generic arguments and `a` for what the caller picks. Its calls need the two `let instance` lines.

```antt
there_and_back-by_hand G B g uses met _ =
    implementing_plain src.there_and_back [ concrete_of g.T.name ] contracts.there_and_back-contract none B g
      (known_by G B.callees goals.there_and_back-uses uses) refl refl
      λ no_limit (a, _) τ t lasts suits. do
        let instance unlimited = no_limit
        let instance calm = entered B t suits
        let has = use_among G B.callees goals.there_and_back-uses uses
        let T = g.T.name
        let c = concrete_of T
        let p = nth_pointer a.values 0
        let m = left_of (right_of a.models)
        let v = first_value (other_values a.values)
        have [ "pre" ] [ "arguments", "_", "bytes" ] itself
        have [ "arguments" ] [ "_", "value", "_" ] itself
        naming_pointer 0 refl λ is_raw. is_raw
```

`"pre"` is `arguments ∗ clause ∗ star₁ ∗ star₂ ..`, and `have` splits it. The last name takes all that is left.

- `arguments` is one group, with an `own` for each argument and then `emp`, which owns nothing.
- `clause` has the `requires` and what the caller allows, so it is always there. Name it `"requires"`, and after `asked ← learn [ "requires" ] (asked_possible _)`, the `requires` is `asked.1.0`.
- Each `requires*` is a star. A function whose only starred clauses are `ensures*` has `emp` here, and one with none has just two parts.

A ghost parameter `model` is `(ghost_of a).model`. The arguments are the first locals, but a step can't compute with one until it knows the value's form:

- `naming_pointer` makes local 0 the pointer `p` above. `naming_latest_pointer` does that for a call's result.
- `_ ← naming_size _ _ G 1 "count" refl` makes local 1 the `usize` `nth_number a.models 1`. It takes that argument's `own` off the front of `"count"`, which is the rest of the group.
- Other integers have no such step. [This proof](../library/core/proofs/Unsafe/Memory/RawBytes.antt) reads a `u8` with `scalar_out`, `typing` and `rewriting`. Its lemma `as_byte` is private, but `value_of_content (is_unsigned u8 refl)` serves.

For a scalar result, give `leaving` a `plain_result` if no clause is starred, and a `starred_result` if any is, even only a `requires*`. The latter takes the proof of a plain `ensures` wrapped in `record { lower = .. }`. For another result, start with `choosing` its model, as `there_and_back` does, and end with `with_clause` if the function has an `ensures`, or else `with_plain`. `pair_in` makes a pair.

## Calling a function

A call sees only its callee's contract. State what the call takes and gives as a `CanCall`, and prove that `by_contract`. The same proof goes on to `ptr::write_unaligned(target, value)`:

```antt
let write = core.ptr-unaligned-write_unaligned-contract
let writing :
    CanCall B τ t (callee_at write S.declarations (record { T = g.T }))
      [ (raw_pointer_type, ptr p), (c, v) ]
      (own T m v ∗ raw_bytes p (size_of T))
      (λ _. mean (stored_at T p m))
      unit_type =
  by_contract (with_bound B write (record { T = g.T }))
    (bounded_callee G B write (record { T = g.T }) (has (calls_function write) refl) (tt, met))
    (passing_in [] [ pointer_model p, m ] [ ptr p, v ]) refl
    (lasts, passed_on B t _ suits, may_call_at B B.witnesses.during B.witnesses.level 1)
    (mono (add_emp ⨾ mono (scalar_owned G _ (ptr p)) alone)
      (with_plain (λ _. asking_only B.wanted tt) ⨾ comm _ _))
    λ w _. starred_part _ _ (λ _. mean (stored_at T p m)) w
past_copies refl
_ ← calling_at directly writing [ "value", "bytes" ] "stored" refl itself
```

In order, `by_contract` takes:

1. The contract, at the call's generic arguments.
2. That the program has the callee, and its bounds are met. `has` finds an entry of `uses`. For a callee with no bound, `(tt, met)` is usually `(tt, tt)`. But a callee may have bounds that its source doesn't write: `add::<u8>` needs `(tt, (for_ever, tt))`. The probe `{! met !}` shows the shape of your own.
3. The arguments' models and values, and `refl`. `Written.with_ghost` also passes ghost arguments.
4. That the call suits this lifetime and thread, does only what its caller may, and ends if it has to.
5. That what you give up entails its precondition. For a total callee that can't panic, `asking_only` proves the `clause`. After `implementing_listed`, use `asking_listed`, or `asking_fallibly` in an allocator.
6. That its postcondition entails what you get. `plain_part` reads a plain one. `starred_part` reads a starred one that ignores the result or takes it as a pointer, and `starred_size` a fact about a `usize`.

`f-contract` is in `Rattle.CRATE.contracts` if `f` is a trait's method, `main` or `pub`, even in a private module, and otherwise in `Rattle.CRATE.crate.contracts`. Facts about the host, such as that atomics are aligned, are in `uses` under [fixed numbers](../logic/descriptions/src/Linking/HostFacts.antt). `fact_among` finds one, as [here](../library/core/tests/marked/proofs/Lib.antt).

`invoking` takes the same parts with no `CanCall`, and leaves the postcondition under a name. There are two sets of steps for those parts. Keep to one for each call.

In a function with no mark, `uses` may list a callee under `calls_partially`. Then `the_callee`, `the_row` and `drops_atomic` fail with "expected `none ≡ some ..`". Use `the_partial`, or `called_partially` as [this proof](../tests/programs/queue/tasks/proofs/Shim.antt) does. There is no such step yet for rows or for `ScalarDrops`, so mark the function `#[total]` if you can.

| The callee's bounds | Callee | One with `spec rows` | Contract | Lifetime | May call |
|---|---|---|---|---|---|
| None, or met for ever, as by `u8` | `the_callee` | `the_row` | `callee_contract` | `⊑_static` | `calls_down` |
| Met by the caller's own, in `met` | `bounded_callee` | `bounded_row` | `with_bound` | From `lasts` | `calls_bounded` |

- A type argument such as `u8` is `unsigned_source u8`, and `for_ever` meets the bound that it lasts. For a `T` behind a `&'a`, that is `live_throughout G B g.T-lives T met.0 met.1.0`.
- A row names its own lifetime.
- `finding G B met` passes on that the heap is alive, to a call that allocates or frees.
- Use `only_starred` for a callee with a `requires*`, and `without_starred` for one with only an `ensures*`.
- `starred_fact` reads an `ensures*` that is a fact about the result, and `rewriting_latest` puts that in the local.

## Borrows

The signature's first lifetime is `κ = a.ghost.0 0`, and `⊑_trans lasts (meet_left κ _)` shows that the call is within it. That is `in_use` below. Opening a borrow takes `"alive"`, and closing it gives that back. These steps need `let instance builtins = G.runtime.builtins`, and those on slices also need `slices_used`.

### Reading through a `&`

```rattle
pub unsafe fn byte_at(bytes: &[u8], index: usize) -> u8
    requires { index < length bytes.now }
    ensures { get_elem? bytes.now index ≡ Some result }
{
    unsafe { *bytes.as_ptr().add(index) }
}
```

[Its proof](../tests/programs/by_hand/slice/proofs/Lib.antt) opens the slice's `own`, and then calls `as_ptr`, which has rows.

```antt
facts ← obtain "slice" (ref_slice_out _ κ byte.name (left_of a.models) slice)
let as_ptr = core.slice-impl-RefSlice-a-T-as_ptr-contract
let rows = core.slice-impl-RefSlice-a-T-as_ptr-rows
_ ←
    invoking τ t
      (the_row G B as_ptr rows (record { lifetime-a = []; T = byte })
        (has (calls_rows lower_rank as_ptr rows) refl) (tt, (for_ever, (for_ever, tt)))
        (row_for_index tt))
      slice [] "field" refl ⊑_static (passed_on B t _ suits) (calls_down B 1) itself
is_start ← obtain "field" itself
```

`*const T::add` ensures `elements_away`, which `away_is_element` turns into the `element` that `*mut T::add` ensures. The load then takes a share of one byte, for as long as it holds the token. `one_shared` uses the elements up, so a loop first copies them with `shared_places_twice`. For a `&u8`, `ref_out` gives the `shared`.

```antt
have [ "slice" ] [ "byte" ] (one_shared byte.name κ start models index inside)
update [ "byte", "alive" ] [ "byte", "alive" ]
    (look_scalar _ τ (model_at models index) slot in_use)
