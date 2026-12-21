# Assembly

An `asm fn` is an ordinary function with machine code that is proved to give the same answer. It is for kernels that the compiler doesn't write well. It is no way out of the language: the code can only compute on its arguments.

```rattle
#[total]
asm fn add_scaled(to: &mut [u32], from: &[u32], scale: u32)
    requires { length to.old ≡ length from.now }
    ensures { specs.IsScaledSum to.old from.now scale to.new }
    for "x86-64-v3" { specs.in_avx2 }
{
    // The reference, in Rattle.
}
```

[`tests/programs/assembly`](../../tests/programs/assembly) has all of it.

## Big ideas

- **The code is a term of AnTT,** a list of instructions, so a function can unroll or generate it.
- **The code and the reference meet one contract, which allows one answer.** So they agree wherever the `requires` holds, unless one aborts, as for lack of heap or stack. Callers see only the contract.
- **A verdict covers the code,** if the build's processor can run it. Its program has the code in place of the reference, and runs it on a small machine. The backend's proof shows that x86-64 follows that machine.
- **An unproved build runs the reference,** as the interpreter does.

## Writing one

1. Write the code in the braces after `for`, as `machine_code [ add rcx r8, vpaddw ymm1 ymm2 (at rdi 32), ret ]`, and name what it uses in `ghost { from RattleAssembly.Mnemonics use … };`. A proof calls it `assembly.f-body`. Or write a `Body` in `specs/`, as an `abbrev`, where `Notation` takes sizes and numbers as arguments. The destination comes first. Its `Claims` is anything else that the crate has to prove of the code, or `Unit`.
2. Prove the reference, like any function.
3. Prove `Implements`, as `f-asm-by_hand`: name the answer, show that the contract allows it and no other, and run the code. It takes `this-call`, the parameters, their `AreValid` and the `requires`.

`begin` and `run` compute what is left to show up to the next label:

| At | Give |
|---|---|
| An access to memory | `within area index`, a proof that it lies there, and the rest |
| A conditional jump | Both ways |
| A label | `From` that label. For a loop, that is a lemma which calls itself on a smaller number |
| `ret` | That the saved registers, the result and each `&mut` are right |

Areas count from 0: each reference in order, then the frame, then the arguments on the stack. These rules need an access to cover whole elements. `Proofs/Lanes` takes vectors apart, `Proofs/Bits` and `Proofs/Masks` do so for masks, and `Proofs/Filling` serves a loop that writes an array in order. `begin` gives an `IsEntry`, whose `passes` has a fact for each word or float.

