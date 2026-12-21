# fixtures/cubical-slips: shapes over the cubical library that the emitter once printed wrongly

A small Agda development over cubical-0.9, written for this purpose, as `fixtures/slips` is for code that needs no library.
Each module but `RevOwn`, `DeadFaces` and `IsOneBinder` holds a shape for which the converter once emitted text that AnTT admitted and that meant something else; `RevOwn` holds one that came out right only by the order in which the module's declarations happened to be emitted, `DeadFaces` one that AnTT refused, `IsOneBinder` an exception to a rule.
`Fillers`: where Agda applies a path at `i ∧ j`, `i ∨ j` or `~ i`, the converter writes one of the support module's interval fillers by name, `meet (λ k. p k) i j`.
The module declares definitions of its own called `meet` and `join`, of the fillers' type.
AnTT reads a bare name as the module's own declaration from where that is declared, so the filler inside `conn∧` and `conn∨` was read as the definition above it: another function, which AnTT admitted, and only the equations `test∧` and `test∨` showed it.
Beside a name of the module's own, and beside a field of that spelling inside its record's declaration (`Sym`, whose field `rev` a later field's type applies at `~ i`), the converter writes the filler qualified, `Cubical.Core.Everything.meet`; a name that the module itself declares it also leaves out of the import's using list.
`lab` has a hidden argument spelled like a filler: the converter makes that argument explicit and primes it, so the filler stays bare there.
In `lab-sig` the hidden argument stays hidden, so its label `rev` cannot be changed, and the filler in the signature is written qualified.
`ToEquiv` (with `ToEquivDep`): Agda's equivalences carry their contractibility proof in another shape than AnTT's `V` wants, so the converter reshapes the equivalence of a `Glue`'s face inline, under binders that it writes itself: `λ b. ((e.1.equiv-proof b).0 , λ fib k. …)`.
The face's equivalence was translated before those binders existed, and here it mentions the imported `b`, which is printed bare: under `λ b.` it meant the bound point.
The two are equal as equivalences only propositionally, so AnTT admitted either text.
The converter keeps each of the four binders off every name that the translated equivalence mentions: `λ b'.`.
`RevOwn`: the same reshaping, and a path reversed at `~ i`, in a module with a definition of its own called `rev`; both write the filler `rev` qualified.
`OwnSigma`, `OwnEq` and `OwnPath`: the converter also writes the support module's `Σ` (for Agda's built-in one short of its arguments), `◌≡◌` (for every homogeneous path type) and `Path` (for the library's one short of its arguments) by name, and each of these modules hides the library's name and declares its own of that spelling: a Σ that means Π, an inductive equality, an inductive family.
The bare name was read as the own declaration, so `zs`, `zt`, `to-own` and `pp` were admitted at other meanings; each is written qualified now, and the equations `test-zt`, `use`, `path`, `test-pp` and the pair `pair` fit the right reading only.
`OwnUnit`: for Agda's unit type and its element the converter writes AnTT's built-in `Unit {0}` and `tt`; beside a data type of the module's own called `Unit` that takes a level, with constructors `tt` and `tt2`, they were read as the own ones (`test-η`, Agda's η for its unit type, shows it), and are written `Prim.Unit` and `Prim.tt` there.
`SplitImp` (with `SplitDep`): a function `g` over a pair, which the converter splits into a private definition `g-split` over the pair's components, in a module that imports a definition `split` from a submodule called `g` of another module, which is spelled `g-split` too.
The call of the import inside the helper was read as the helper's own call; `test-g` states Agda's value.
The helper avoids every definition in the dumps that is spelled like it: it is `g-split'`.
(`fixtures/slips` has the same for a folded λ's name; this one is here because the split is of Agda's built-in Σ, and `fixtures/slips` uses no builtin.)
