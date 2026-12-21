# fixtures/modules: Agda's named modules as AnTT modules

A small Agda development for `src/emit/modules.rs`. Its equations hold by `refl` at Agda's values.

- `Above`: a module that nothing else in the file needs is a child that uses the file. It has a data type, a nested module, a name that it also imports, and a definition of its own name beside it. `Few` is too small for a module, and `Above.Above` is called like the file.
- `Below`: modules that the file needs stand below its private module `Defs`, with what they need of the file. One is a record's. Hidden arguments are spelled like a module, like one of its names, and like a name that moved.
