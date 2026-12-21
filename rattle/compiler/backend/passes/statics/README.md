# Loads of read-only statics

A load of a scalar from a read-only static becomes that scalar, a load of a short array or variant of scalars is built from them, and a test of a variant there becomes its number, so that the other passes can compute with them.

## Big ideas

- **The machine promises answers.** A static's block has a fixed id and start, and nothing can write a read-only one. `../common/theory` proves that of every run (`Proofs/Refinement/Expected.antt`), and a refinement may rely on it.
- **It runs first,** in a build of the whole program, **and after the optimizer,** there or by crates, when inlining and unrolling have shown which part is read.

## What to read
