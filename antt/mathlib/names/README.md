# Lean's names

- `Algebra.tsv`, `Order.tsv` and so on: one table for each area. A line `# M` names the module `mathlib.M` of the rows below it. A row has Lean's name, the name here, the name in that module if it is another, and the translator's name if it is another. A row with no Lean name is notation, or was made by the translation.
- `aliases.tsv`: Lean's deprecated names, aliases and exported names that have no declaration of their own here, with what they stand for.
- `fields.tsv`: the label for each field of a structure, and each constructor. A structure is built by `record { … }`.
- `instances.tsv`: each instance, but those of `Underlying` and of the class `Along`, with the type that it gives; a remark tells Lean's that can't be marked here and those that are scoped or local in Lean.
- `added.tsv`: in the form of the area tables, what was written by hand after the translation. The translator doesn't read it, so `held` compares no row of it, with a Lean name or not.
- `notation.tsv`: the Lean term for which each operator stands; on lists and multisets `⊆` and `⊇` stand for `HasSubset.Subset`, and on multisets `⊂` and `⊃` for `HasSSubset.SSubset`.
- `defaults.tsv`: each name that fills in Lean's default arguments, with the arguments that it still takes, the name of the general form and the term for which it stands. The area tables have the general form, and `added.tsv` the short one.
- `levels.tsv`: the order of the level parameters, where it isn't Lean's.
- `open.tsv`: the types that unfold here, so that look-ups see through them, and that Lean's look-ups keep shut.
- `Unwritten.tsv`, `casts.tsv`, `labels.tsv`, `noinst.tsv`, `spelling.tsv`, `unfold.tsv`: for the translator, in its own spelling, when it writes a client of the library. The second column of `unfold.tsv` has the library's paths.

## Names from AnTT's own libraries

What `mathlib.Base` passes on:

| Lean | here | module |
|---|---|---|
| `Bool.false` | `false` | `mathlib.Base.Data` |
| `Bool.true` | `true` | `mathlib.Base.Data` |
| `Empty` | `Empty` | `mathlib.Base.Std.Types` |
| `Eq.to_iff` | `Iff.of_eq` | `mathlib.Base.Exact.Aliases.Iff` |
| `Equiv` | `Equiv` | `mathlib.Base.Std.Equivs` |
| `Fin` | `Fin` | `mathlib.Base.Std.Fins` |
| `Iff.of_eq` | `Iff.of_eq` | `mathlib.Base.Exact.Aliases.Iff` |
| `Int.add` | `Int.add` | `mathlib.Base.Int.Int` |
| `Int.beq'` | `Int.beq'` | `mathlib.Base.Int.Int` |
| `Int.ble'` | `Int.ble'` | `mathlib.Base.Int.Int` |
| `Int.blt'` | `Int.blt'` | `mathlib.Base.Int.Int` |
| `Int.ediv` | `Int.ediv` | `mathlib.Base.Int.Int` |
| `Int.emod` | `Int.emod` | `mathlib.Base.Int.Int` |
| `Int.mul_emod_right` | `Int.mul-emod_right` | `mathlib.Base.Int.Laws.Int` |
| `Int.mul` | `Int.mul` | `mathlib.Base.Int.Int` |
| `Int.natAbs` | `Int.nat_abs` | `mathlib.Base.Int.Int` |
| `Int.negOfNat` | `Int.neg_of_nat` | `mathlib.Base.Int.Int` |
| `Int.negSucc` | `Int.neg_succ` | `mathlib.Base.Int.Int` |
| `Int.neg` | `Int.neg` | `mathlib.Base.Int.Int` |
| `Int.ofNat` | `Int.of_nat` | `mathlib.Base.Int.Int` |
| `Int.pow` | `Int.pow` | `mathlib.Base.Int.Int` |
| `Int.sign` | `Int.sign` | `mathlib.Base.Int.Int` |
| `Int.subNatNat` | `Int.sub_nat_nat` | `mathlib.Base.Int.Int` |
| `Int.toNat` | `Int.to_nat` | `mathlib.Base.Int.Int` |
| `List.cons` | `List.cons` | `mathlib.Base.Std.Types.List` |
