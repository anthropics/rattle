# antt-proved

`kernels/proved` and the three crates below it are the second kernel behind the wire (`wire.md`). `antt-core` runs it, and a build by `tools/cfg/recheck.toml` asks it after each yes of `antt-judge`.
Charon and Aeneas translate its rules to Lean, where that translation is proved sound. The proof is not published, and is kept outside this tree. Paths of Lean files below are from the proof's folder `Antt`.

## What is proved

`Main.lean`, on Lean's three axioms. Suppose that the translated kernel says yes to a sequence of parts. Take a set of items that holds all that its items mention and the types of literals, none of it on trust.

- The set is well formed by the rules in `Rules/`.
- If it has no axiom and lacks no body, it has a model, and none of its unsealed definitions states as its type a data type with no level, parameter, index or constructor, such as ⊥. Of a seal, or an alias of such a type, this follows from the model, and is not stated.

`bytes_to_verdict` says the same, with the same limit, of the bytes of a session's frames and of which of them got a yes.

`antt-core` has the kernel check each body that it keeps, and then asks the kernel's own tables whether these premises hold (`census.rs`, which is not proved). The build that rechecks does not: it hands over on trust what it loads and the bodies that were promised.

## What is not

- **The rules of `theory.md`.** The proof's rules are looser in places: universes are cumulative, annotations are dropped, a sealed constant is its definition, and injectivity of most formers is a rule. They are stricter elsewhere, so the consistency of `theory.md` doesn't follow. It says nothing of sealing, nor of `antt-judge`.
- **A model under an axiom.** An item that rests on `lem` or `ac` is derivable from it by those rules, and no more is shown.
- **A live session,** or the build that rechecks: the theorem is of a whole recheck.
- **That a no is right,** or that the reads in an answer are whole. A panic, an overflow and a limit count as refusals; at the first two, `antt-core` checks the inputs again in order, and doesn't pass.
- **That the door runs as described.** `Session.lean` and `Exchanges.lean` describe by hand how `kernels/proved/src/lib.rs` drives the translated code.

## What a yes rests on

- `kernels/proved`, as the head of its `lib.rs` says; `knot.rs`; the store's `raw.rs`, `pool.rs` and `life.rs`, against `Refine/Store/Raw.lean`; `antt-proved-wide` and `num-bigint`, against `Refine/Std.lean`. Miri runs over the store and over small sessions (`kernels/proved/miri.sh`), but not over a heap that grows.
- That each function under `advice/` and in the store's `hint.rs` depends on its arguments alone, but that `hint.rs` may unwind for lack of room and picks addresses at random; that neither advice nor `shelf.rs` keeps a tree past a task; that no tree of a draft heap outlives its part; and that each lasting heap lives as long as its session.
