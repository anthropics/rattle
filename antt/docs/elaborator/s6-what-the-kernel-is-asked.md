*Part of the AnTT elaborator specification; [`README.md`](README.md) in this directory is the entry and indexes the chapters.*

### 6.8 What the kernel is asked beside a definition

Four things: that every written clause holds by computation; that text which is read and dropped is well typed (s4 §4.16), and a twin equal to what it stands for (s4 R4.12.11); whether two sides of a long comparison are equal (s4 R4.1.12); and, while a tactic runs, whether its proof has the goal's type.
Code: `antt-refiner`'s `matches/clauses.rs`, `stated.rs`, `called.rs`, `again.rs`; `lift.rs`.

**Every written clause holds by `refl`** (matches §13).
A clause `f p̄ = e` states an equation, and the function is admitted only if it holds of what was compiled.
The check is a net under the compiler of matches: the kernel types the compiled term, and does not know the clauses.

- R6.8.1 **By whose word.**
  Once `f` is admitted the kernel is asked, from nothing, whether `λ Γ Δ. refl` has the type `(Γ Δ) → let f′ = f Γ in Id T (f′ p̄) e`.
  If `T` is no Kan type, it is whether `f′ p̄` lies in `T [ ⊤ ↦ e ]`.
  A clause that is asked by itself (R6.8.2) is the judgment `λ Γ Δ. f p̄ ≡ λ Γ Δ. e`.
  For a sealed `f` stands `f.@unfolding *`, under the proofs of its line's symbols.
  Nothing is asked beside a hole or an open blank.
- R6.8.2 All clauses of a function are one question, over the variables that they have in common; if the answer is no yes, they are asked one by one, which places a no (`ClauseNotConfirmed` at the clause) and makes a limit a clause's.
  The definitions through which the compiler computes (`rec_below`, `Below`, `no_confusion`) are handed along, to be unfolded first; that moves cost alone.
- R6.8.3 **The left side** comes from the text and the declared type, by a walk that shares no reader with the compiler: a variable for each name, blank and omitted implicit; index equations in order, by first-order steps (equal; a variable; a record by its fields; one constructor; a field of a variable by η); what is stuck waits.
  Δ is the variables that are left, in the order of dependence.
  Where the indices stay stuck, the clause is stated over its leaf's own variables, and the text is held to what stands there.
- R6.8.4 **The right side** is the clause's text, read a second time in Γ and Δ, with the functions as variables of their declared types, in a trial that is dropped.
  It takes `where` functions, tactics' terms, inner forms and the constants of `unfold … in` from the first reading, carried over from the leaf, so what is nested is not read again for each level; the text under `unfold … in` is read again and held to its constant.
