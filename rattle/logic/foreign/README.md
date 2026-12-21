# Foreign code

What a verdict says of a program that calls foreign functions: whatever they do, if each keeps its contract, the program's MIR keeps `main`'s claim. Read `Verified`. Of `Linking`, only `contents_of` is trusted, since the axioms cite it, as they do `linux_host`. So are `code_of`, `all_contents` and `all_linked`, in `../statements/src/Linking/{Programs,Staged}.antt`, and what those cite.

- **A foreign function has no MIR.** It is any tree, and the contracts are a hypothesis about those trees.
- **The logic's meaning of a contract is trusted here,** since `Keeps` uses it. `IsVerified` needs only MIR's semantics.
