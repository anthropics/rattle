

# An own name that a nearer name hides
`agda/OwnCtorField.agda`: a data constructor `x` declared in a named submodule `Sub`, then a record with a field `x` and a field `c : Sub.x ≡ x`.
`fixtures/redump.sh` makes the dump again (Agda 2.8.0).
Agda accepts it, since `Sub.x` is not in scope bare.
It is not part of a fixture library, whose modules must all be admitted; a unit test in `src/main.rs` emits the dump and reads the text.
So the converter writes the constructor's whole path there, `package.L.OwnCtorField.x`.
The converter spells an own constructor by its last segment, `x`, and inside a record's declaration AnTT reads a bare `x` as the field, so `c : … x x` would be field ≡ field: another record, which AnTT admits.
The data type `W` stands under such an argument in its own declaration, where AnTT reads no whole path: the converter writes a hole and says why.
The function `f` has the same clash under a hidden argument `{x : Sub.T}`, whose name is a label that the converter does not prime.
