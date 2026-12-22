



# Lowering
## What the proofs don't show
- A static is shown to hold what its initializer returns only if that body `is_well_formed`, which the compiler [tests only in part](../body/README.md).
- C calls stay trusted: the bytes that cross are unstated, and any signature may be refused.
- The spec of the built-in types and impls transcribes the code. It doesn't show that they drop or call rightly.
Lowers typed bodies and items to MIR. It takes only what `known` has admitted.
| A body | `compiler/body/specs/Lowering.antt`, by `specs/Lowers.antt` |
| A trait, an impl, a static or a foreign function | `specs/Traits.antt`, `specs/OfImpls.antt`, `specs/Statics.antt` and `specs/Foreign.antt` |
| A type, a thread local or an upcast | `specs/Items.antt` |
| The types and impls that no source declares | `specs/BuiltIns.antt` |
| What | Stated in |
|---|---|
