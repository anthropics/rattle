# The translator that wrote the library

It shares its encoding with [`../translate`](../translate/README.md); read that first. It differs in three ways:

- **AnTT's own types.** ℕ, ℤ, ℚ, ℝ, `Fin`, lists, pairs and others are those of AnTT's libraries. `base/NAMES.tsv` says which name of the library's `Base`, in the translator's spelling, stands for which constant of Lean, and `base/ov` restates in Lean what leaned on the old bodies, some definitions that choose what is unique, and 16 instances whose data have shut names here or come by another road.
- **Shut definitions.** Most of what Lean doesn't mark reducible stays shut; some 3,000 definitions that hold types or that statements must see through stay open (`base/OPEN.txt`, `base/LOOSE.txt`), and some 110 are shut against Lean's marks (`base/SHUT.txt`). So are `≤`, `∈`, `norm` and some other functions of classes (`HEADS` and `FIELDS` in `src/env.rs`). Where a statement or an open body needs such a definition to unfold, it gets a cast. Five types are boxes, records of one field whose casts are the constructor and the field (`base/BOXED.txt`). `seal.sh` finds the casts.
- **Readable text.** It can leave out levels, implicit arguments and instances, use notation, and write proofs as calls of tactics.

`run.sh` uses it in two ways, both with every argument written out. Both must know what the library offers, so `tables.sh` first rebuilds that from the compiled Mathlib: the casts, and for each constant its binders and whether it unfolds (`interface.tsv`; `src/table.rs` has the format). `over.sh` then translates, and `link.py` points each name at its place in the library, by the tables in `names/`.
The translator's name is the name here with dashes for dots, or the last column of an area table. The translator reads `Base` from a copy in that spelling with no named blocks, which `link.py flat` writes.

## client

It writes the declarations that the final theorems need and the library lacks. A private helper of the library is translated again, under `Support`. Nothing in this folder is trusted for that: a fault makes AnTT refuse.

## held

It writes, for the declarations that `names/` or `base/NAMES.tsv` tie to a constant of Lean, texts that check only if the two agree. `WORK/out/held.tsv` says what was compared for each, and `WORK/unheld.txt` lists those with no text. The run prints the counts; they don't decide the verdict, so read them.

| kind | what AnTT checks |
|---|---|
| statement, inductive type, constructor or recursor | the library's declaration has the type that Lean's translates to |
| type and body | that, and it equals Lean's body by `refl` |
| type and clauses | that, and each clause of Lean's structural recursion holds by `refl` |
| type alone | the type only: projections, functions on AnTT's own types or by other rules than Lean's, derived decisions, the boxes of `base/BOXED.txt`, opaque constants, and clauses that couldn't be written |
| written again | the library has left this part of a type out (a constructor, recursor, projection or code), and its translation checks over the rest; so a record has just Lean's fields, but for proofs that its constructor derives (`Algebra.laws`), and a data type just Lean's constructors |
