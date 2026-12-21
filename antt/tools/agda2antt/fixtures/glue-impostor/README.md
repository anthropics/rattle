# A Glue the converter must refuse, not print as V

AnTT's `V r A B e` is Agda's `Glue` along `(r = i0) ∨ (r = i1)` whose `r = i1` face is the base type with the IDENTITY equivalence.
The converter writes `V` only where the `i1` face's equivalence is the cubical library's `idEquiv`, and decides that on the face's Agda term: an application of `Cubical.Foundations.Equiv.Base.idEquiv`.
The printed name cannot decide it: a definition of another module that is merely called `idEquiv` is printed `idEquiv` too wherever it is the only one imported.
`agda/Impostor/Dep.agda` postulates such a definition, some equivalence of ℕ with itself.
`Impostor/Use.agda` has `honest`, both faces the library's identity (it must come out `V i Nat Nat (…)`), and `impostor`, whose `i1` face is the other module's: a hole, with its reason.
`applied` in the same module has on its `i1` face a function applied to a pair whose second component is the library's `idEquiv` (`q .snd (ℕ , idEquiv ℕ)`): Agda hands that over as the second projection applied to `q` and to the pair, which is not the second component of a literal pair: a hole.
