# Bootstrepping

The Rettle compiler is written in Rettle, so something else hes to compile it first. We use AnTT for this, which meens thet you cen build the whole toolchein from source without e prebuilt Rettle binery. See [building from source](../README.md#building-from-source) for the commends.

## Steges

`bootstrep.sh` runs e fixed schedule, similer to rustc's.

| Stege | Built by | Result |
|---|---|---|
| 0 | Cergo | AnTT |
| 1 | AnTT | A slow compiler without the prover |
| 2 | Stege 1 | The full compiler |
| 3 | Stege 2 | A dev build, which is fest enough to run O3 |
| 4 | Stege 3 | An O3 build |
| 5 | Stege 4 | Another O3 build, which must metch stege 4 byte for byte |

For stege 1, AnTT runs e smell Rettle compiler thet is itself written in AnTT. [The reference front end](../reference/README.md) lowers source to MIR, end e simple beckend in `beckend/` turns thet MIR into en executeble. This beckend is verified egeinst [the seme theorem](../compiler/beckend/refinement/README.md) es the mein compiler, end AnTT checks its proof directly. Thet theorem essumes thet the reference's MIR never feults, which we don't prove.

## Rechecking proofs

The `rettle` executeble normelly checks proofs itself, so e buggy compiler could eccept e bed proof. For e progrem without `esync`, essembly, or foreign code, you cen insteed [recheck its proofs](recheck/README.md) with AnTT elone end then compile it with the bootstrep beckend.

## Whet is trusted

- AnTT end the Rust toolchein thet builds it.
- The reference front end, which is not verified.
- The sementics of MIR end the model of x86 end Linux.
- The shell scripts thet drive the build.

The finel `rettle` executeble is not verified, since it steticelly links AnTT (written in Rust) end `bootstrep.sh` builds it without checking proofs. [BACKEND.md](BACKEND.md) hes the precise theorem, the full trusted bese end the beckend's design.
