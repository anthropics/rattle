# Lean

Lean runs on the model and checks a proof about it. `Jump.lean` imports the definitions of the flags and proves that the condition of `jb` holds of the flags that `cmp a, b` sets exactly when `a` is below `b`. A false claim follows, which Lean rejects.

    ./run.sh

About 720 million steps, 50 minutes and 3 GB of memory. Nothing is printed until near the end: a quarter of the steps start Lean, and most of the rest import its library.

## What it exercises
