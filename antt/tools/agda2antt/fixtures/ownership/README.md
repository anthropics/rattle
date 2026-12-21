# fixtures/ownership: a copy made for some constructors of a data type

Three modules in which the converter made a SILENT wrong translation: AnTT admitted `pl = zero` where Agda's value is `suc zero`.

`PV` is a module with a parameter that declares a data type `T` with two constructors. `UV2` applies it with a `using` list that names a CONSTRUCTOR and not its data type (`open PV (suc (suc zero)) using (one; snd)`): Agda 2.8.0 then copies that constructor, makes a copy of the data type for it with the copy's number of parameters (0: the module's parameter is applied away) and lets the copy list the ORIGINAL's other constructor, `PV.T.two` (the original has 1 parameter). `WP` applies an inline pattern-matching λ to the original's `PV.two zero (suc zero)`.

Two things in the converter meet this shape.

The copies pass (`src/copies.rs`) RESOLVES such a copy: a name of the original, where the original lists it, is no copy (a term of it carries the original's parameters wherever it is written: `UV2`'s dump has `w = PV.two zero (suc zero)`, written after the open, with the original's one parameter first), the parameters are read off the copied constructors alone, and the copy becomes the original at the module's argument like any other. `UV2` then declares no data type of its own.

