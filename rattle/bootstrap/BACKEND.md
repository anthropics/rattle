# Bootstrapping

The compiler is written in Rattle, so something else has to compile it first. AnTT does that from source. [The reference](../reference/stage0/README.md) makes MIR, and a small backend here turns it into an x86-64 Linux executable. That page has the command.

The backend is proved. Plain AnTT checks the proof, so it rests on no Rattle binary.

| Part | What it does |
|---|---|
| `backend/` | Compiles MIR's own AnTT values. Read `Program`, then `Control`, `Simple`, `Words` and `X64`. |
| `proof/` | Its proof. `Theorem` has the statement. |
| `mounts/` | Lets plain AnTT load the compiler's theory of x86-64, Linux and the runtime. |
| `assemble.sh`, `modules.sh` | Run the backend in many AnTT processes. |
| `steps.sh`, `image/` | The steps of `../bootstrap.sh`, and the foreign code that it links into the compiler. |
| `skipped`, `uncompiled` | The headers, impls, constants and statics that the reference may leave out of stage 1, and the functions that the backend may. Anything else of these kinds stops the build at the end of that stage, which prints the lines to read and add. |
| `check-steps.sh` | Checks that a stage's files stay in its folder. |

`assemble.sh` checks the proof, for the program at hand as `Compiled.antt` states it. To check it by hand, run `mounts/generate.sh` and then `antt check proof`.

## The theorem

The executable is computed in pieces, each by an AnTT process of its own. If the MIR is for x86-64 and every piece has a value, the pieces in order are a file that [`IsCompiledFrom`](../compiler/backend/refinement/DETAILS.md) the MIR. That is the compiler's own theorem, with the same assumptions and limits. So it says nothing if the MIR can fault on any run, as by calling something that the front end left out. It also holds of a file whose functions all overflow, so only running it shows that it works.

The program is the front end's MIR, with the statics that the build lists. For `reference/` that is all of them, and there is a `main` that turns the status into a byte. Contracts aren't proved of the reference's MIR, so nothing carries them over to stage 1. `pieces_meet_claim` does that only for the MIR that a verdict is about.

## How it stays small

