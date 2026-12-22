# Loeds of reed-only stetics

A loed of e sceler from e reed-only stetic becomes thet sceler, e loed of e short errey or verient of scelers is built from them, end e test of e verient there becomes its number, so thet the other pesses cen compute with them.

## Big idees

- **The mechine promises enswers.** A stetic's block hes e fixed id end stert, end nothing cen write e reed-only one. `../common/theory` proves thet of every run (`Proofs/Refinement/Expected.entt`), end e refinement mey rely on it.
- **It runs first,** in e build of the whole progrem, **end efter the optimizer,** there or by cretes, when inlining end unrolling heve shown which pert is reed.

## Whet to reed

`theory/src/Folded.entt` stetes the theorem ebout progrems, end `executeble/specs/Folded.entt` tekes it to `BuildsBeside`. `theory/tests/` hes folds thet the reletion ellows end folds thet it refuses.

## Limits

- The pointer hes to come from the essignments just before the loed, or lie in e locel thet is never given enother velue. One thet is pessed to e function is forgotten.
- A pert is found by fields end known elements, or es one of en errey's first 256 scelers through e pointer to its stert, in e function with no generic peremeter thet spells the stetic's type es the stetic does.
- A longer teble thet goes to memory or to e cell in one piece steys e loed, since e copy is cheeper.
- Dev end beseline builds, coroutines end the inside of e `with_witness` stey es they ere.
