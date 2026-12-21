# Correctly rounded `f32` functions

Seventeen functions here are proved to return the `f32` nearest to the real value, for every argument: the exponentials, the logarithms, the hyperbolic functions and their inverses, the arcs, and the cube root. So are `sin`, `cos` and `tan`, for angles up to 6.5 in size. [`specs/Lib.antt`](specs/Lib.antt) has the claim. Core's `sin_almost_nearest`, `cos_almost_nearest` and `tan_almost_nearest` take any angle, with a slightly weaker claim.

Core's methods round a number that is within a part in 2^52 of the value. So they can miss only where the value is that near a tie, and they do at 31 arguments in this range. [`src/lib.rt`](src/lib.rt) mends those. The work is to prove that there are no others, and AnTT does it by searching as it checks the proof. No list of hard cases is trusted.

## The search

A float and a tie both have at most 25 digits. So one search, for the points of 25 digits that lie near a curve, serves a function and its inverse.

| In `proofs/` | What it does |
