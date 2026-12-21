# Mathlib and the Generalized Riemann Hypothesis in AnTT

This folder shows that AnTT scales to research mathematics with two large translations from Lean.

- **Mathlib**: `src/` contains nearly all of Lean's Mathlib as an AnTT library, including all but 88 of the 230,940 theorems outside of its tactics and deprecated names. See [the guide](GUIDE.md) for how to use it.
- **The Generalized Riemann Hypothesis**: We translate [an existing Lean proof](https://github.com/lsernau/grh-lean) for Dirichlet L-functions and check it with AnTT. The translation has 1.4 GB of proof terms, so you generate it on your own machine.

None of this is new mathematics. That proof's repository gives the following credit:

> The proof is Levent Alpöge's, with Claude.
> The Lean text in this repository was written by Claude (AI).

## Running it

You will need Linux, Lean 4.35.0, Bash 4.4+, Python 3.10+, Cargo 1.82+, and a release build of AnTT (`cargo build --release -p antt -p antt-core`).

```
git clone https://github.com/lsernau/grh-lean && cd grh-lean && git checkout 72fead10
(cd grh && lake exe cache get && lake build)
