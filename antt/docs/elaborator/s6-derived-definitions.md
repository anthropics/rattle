*Part of the AnTT elaborator specification; [`README.md`](README.md) in this directory is the entry and indexes the chapters.*

## 6. Derived definitions

How clauses and `elim` expressions are compiled is [`matches/`](matches/README.md), which has its own numbering; what it asks of these definitions is `matches/` §9.6 and §18.6.

### 6.7 Derived definitions per data type, and universe bookkeeping

Code: `antt-refiner`'s `derived/`.
They are closed terms, made from the admitted signature.
A host may ask for none (`Built::derives_nothing`), since for many sorts they take long; what needs one is then refused.
`ℓ̄` are the declaration's levels, `κ` one more, which comes last and is primed past `ℓ̄`; `ℓ_Y` is the signature's universe, `L = κ ⊔ ℓ_Y`, and `ps` the parameters.

- R6.7.1 A signature with a path constructor has none; one with an index has the course-of-values equipment alone.
  They are admitted right after the data type, all or none.
  A refusal by the kernel is `Internal`, but for a limit and `LevelTooLarge` (they sit a level above the type); the sorts and constructors stay.
- R6.7.2 A field is *dependent* iff a later type that names it differs, by conversion, from its copy at a new variable.
  So `mk : (n : ℕ) → F n → T` has two plain equations if `F n` computes to `ℕ`.
- R6.7.3 A text names them as the kernel does, `ℕ.no_confusion`, `ℕ.ap_suc`, with the type's parameters as the type takes them.
  If `Y` has a constructor of that name, the word is primed until none has it: `Y.below'`, `Y.ap'_c`.
  Binder order, component order and universes below are part of the surface.

**No confusion**, for each sort `Y` and constructor `c` with fields `Φ_c` of types `I_k`.
The equations `Eqs(t̄; s̄)` are `e_k : Id I_k[s] s_k C_k`, where `C_k` is `t_k` moved along the equations of the dependent fields before it.
- `Y.tail_c_d {ℓ̄}`, for each dependent field `d` with two or more after it: the tail after `d`, as one tuple, moved along `e_d` by `Prim.tr`; later `C_k` are its projections, so the statement is shared and not written out.
