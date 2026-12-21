# From a simple spec to a fast, proved program

Work in this order. Redoing proofs after a change of design is the largest avoidable cost.

1. **Settle the claim.** Ask what a lazy or hostile program could return and still meet it, such as one that ignores an IO error. Note what it leaves free: order, algorithm, layout and rounding.
2. **Run, test and time before proving.** Add a second `rattle_binary` for this, with `proved = False`, `o3 = True` and `whole_program = True`. Test against an independent implementation, and test each inner contract that you plan. Such a build checks no index or overflow. Edits rename goals, so prove once the design holds still.
3. **Write the plain version first.** It follows the spec function by function, and gives you lemmas and an oracle. The fast version gets the same contract text. Give each of its stages a contract on what its result means, and not on how it is stored.
4. **Keep heuristics out of the proof.** A search, an ordering or a schedule needs only bounds and termination. Pass its result through a narrow function whose `requires` asks for validity, or check each guess at run time and fall back to a slow path. Give a structure that is only for speed a `Model` that forgets it.
5. **Put the mathematics in AnTT lemmas that cite no goal,** so that answers are a line or two. A crate's `lemmas/` can be imported by other crates.
