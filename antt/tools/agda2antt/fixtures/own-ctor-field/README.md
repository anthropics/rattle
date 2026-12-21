# An own name that a nearer name hides

`agda/OwnCtorField.agda`: a data constructor `x` declared in a named submodule `Sub`, then a record with a field `x` and a field `c : Sub.x ≡ x`.
Agda accepts it, since `Sub.x` is not in scope bare.
The converter spells an own constructor by its last segment, `x`, and inside a record's declaration AnTT reads a bare `x` as the field, so `c : … x x` would be field ≡ field: another record, which AnTT admits.
So the converter writes the constructor's whole path there, `package.L.OwnCtorField.x`.
