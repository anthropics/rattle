# The AnTT version

AnTT is Anthropic's proof assistant for cubical type theory. This version needs two of its libraries, `lib` and `lib/native`. `../../env.sh` finds them and the program in `ANTT_HOME`, as `../../README.md` says.

Run `../../env.sh antt check X86` here; `--no-cache` checks everything again. The exit status and the line that counts declarations give the verdict. AnTT refuses holes, and axioms that `antt-project.json` does not list; it lists none. AnTT trusts its native arithmetic on numerals. `Proofs/Proved` pairs each statement with its proof, and shows the module of each.

To use the model, run `../../env.sh true` once with `ANTT_HOME` set, mount this folder as `X86` and turn on the native extension `nat`, as `../example/antt-project.json` does. A project that also uses AnTT's two libraries must mount the same folders, not copies. `unfolding X86.Proofs.Unfold.all` lets `refl` run the model. About 1 KB of stores reaches AnTT's step limit.

## Logic

- A Lean `Prop` is a type, `∃` is `×` with a named first part, `∨` is `⊎`, `True` and `False` are `Unit` and `⊥`, a `Bool` in place of a `Prop` is `b ≡ true`, and nothing is truncated. So a step is data, and a proof of an existence statement builds its witness. This makes `Fair` harder to establish for a given run than in Lean, since it must name each time and choose each side.
- A `Run` needs each step as data, so keep relations and simulations untruncated.
- States and predicates are in `Type 0`, so they cannot quantify over types or predicates: use runs, step indices or functions to `Bool`. A field of type `Bool` needs a program, where Lean may decide classically.
- The claims about real systems, here and in `../../x86-user`, are read classically, as in Lean.

## Names

- The namespaces `Sem`, `Insn`, `Decode`, `Encode` and `Theorems` are left out, except in `Sem.run`, `Sem.forM` and `Sem.mapM`.
