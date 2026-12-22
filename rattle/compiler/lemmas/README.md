













# Lemmas
## Processors
## Values
## What mentions a crate
`All` and `Contains` go by index and not by recursion, since `grind` can then use them with no induction.
`Proofs/Numbers` has division and powers of two. `Proofs/Rules` has the rule sets that proofs pass to `grind` and `search`.
A few of these definitions [are trusted](../backend/refinement/DETAILS.md#reading-order), since the compiler's theorem is stated with them.
An AnTT library can't import a crate, so each of these folders is a crate's `specs/`.
Each module of `src/` has only definitions. Its lemmas, if any, are in the module of the same name under `src/Proofs/`.
Look first in AnTT's `native` and `std`, in the semantics' `RattleIntegers`, `RattleIeee` and `RattleLanguage.Options`, and in `base/lists`. This folder adds to those. It defines a few of their functions again, such as `flat_map`, in the form that the proofs need them to compute.
The general definitions and lemmas that the compiler's specs and proofs share. Nothing here is about a pass or an IR.
The optimizer's IRs and its machine instructions get their meaning from these. So a theorem about one of those depends on them, as it does on any spec.
| [`../backend/x86/machine`](../backend/x86/machine) | `machine` | What an instruction's sizes and float operations mean |
| `Bits` | Counting, depositing and extracting bits |
| `Digits` | A number as a list of digits or bytes |
| `Floats` | Negation and conversions on a float's bit pattern |
| `Instructions` | An instruction as its reads, its result and its writes |
| `Integers` | Signs and ranges |
| `Lanes` | A word as a vector |
| `Lists` | Functions on lists: `flat_map`, `filter`, `sum_by` |
| `Memory` | Flat memory, with a permission for each byte |
| `Options`, `Results` | What a contract says of an outcome: `IfSome`, `IfOk` |
| `Processor` | A thread's registers, flags and memory |
| `Quantifiers` | Facts about elements: `All`, `Any`, `Contains` |
| `Sha256` | The steps of SHA-256 on vector registers |
| `Sorting` | Permutations and sorted lists |
| `std` | `std_lemmas` | Orderings, text and maps, in the terms of the standard library's specs |
| `Tests` | Booleans as facts: `IsTrue`, `Decides` |
| `Text` | A string literal as a list of numbers |
| `Widths` | Integer widths and two's complement |
| `Words` | Arithmetic that wraps, shifts and rotations |
| Folder | Crate | What it holds |
| Module | What it defines |
| Module | What it defines |
|---|---|
|---|---|
|---|---|---|
