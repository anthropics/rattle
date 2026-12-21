# The translator

It reads a dump of compiled Lean declarations and writes AnTT source, one module for each Lean module, with every argument written out.
The aim is exactness: where Lean's kernel accepts a term, AnTT accepts its translation. Nothing here is trusted; a fault makes AnTT refuse.

## The encoding

- **Propositions.** `Prop` is `Ω`, and the proofs of `p` are `El p`. Any two of them convert, by η for records, functions and the empty type. A proposition as a value is built from codes (`Allᵖ`, `Andᵖ`, `Eqᵖ`, …), so the translation commutes with substitution.
- **Types.** A type comes with a code, `Coded α`, an embedding into iterative sets. `Type u` as a value is the record `U` of a type and its code, which is a set. So equations of types, choice and quotients work at every level. A signature takes `α` and its code as two arguments. At the end, the codes that a declaration doesn't use are dropped.
- **Levels** stay polymorphic. A constant over `Sort u` serves at `Prop` too, with `El p` for the type, where that gives the same conversions; else it gets a copy.
- **Statements** of theorems have AnTT's own `→`, `≡`, `×`, `↔`, truncated `Σ` and `∨` where Lean's text has the connective at the outside, `p → ⊥` for `¬ p`, and a record at each predicate. A proof that a record holds or a definition takes has `→` and `×` over `El`, so that any two still convert. The translator writes the steps between these and `El`. Statements are Lean's up to conversion: instances and operations are respelled, but for an equation or equivalence whose sides would fall together, and a proposition that Lean reaches through a field may come in AnTT's own form.
- **Inductive types** become `record` and `data`, with recursors over `elim`. An inductive predicate is the least predicate closed under its constructors.

## What AnTT must be told

A kernel replays each comparison that AnTT will meet, on Lean's terms, and leaves a trace.

- **Unfolding.** Definitions in AnTT are shut unless opened. All become `abbrev` but those that Lean marks irreducible and that no signature or `abbrev` needs, which are named on a declaration's `unfolding` line where its trace has them. A theorem with no such line is an `abbrev` too, since that is less for AnTT's kernel to read. Lean's `opaque` constants stay shut. So do the final theorems, which keep all their codes: those named on the command line, and `Bridge.model`. With names, only what they need is written; with none, all is.
- **Steps that AnTT lacks.** A cast along `a = a` computes in AnTT only between equal closed values, and `Acc.rec` doesn't compute. There the translator builds a path along the replay and casts the proof.
- **Large numerals.** `Nat.add` and its kin have Lean's clauses, which run in unary. Where Lean computes on large numerals, the translator makes twins of the functions on the way, over AnTT's native arithmetic, each with a proof that it equals the original, and computes there. A definition whose name ends in `_cert` gets its body over twins, so it doesn't convert with Lean's body. `changed.tsv` lists these (80 for GRH), and the bodies rewritten to need no cast.

## What AnTT's kernel reads

AnTT's kernel reads and types each declaration on its own, so the text is shaped to give it little to do twice.

