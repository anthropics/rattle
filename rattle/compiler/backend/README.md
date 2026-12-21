# The backend

The backend takes MIR to an executable. A preset chooses its passes and its code generator.

| Preset | MIR to MIR | MIR to x86-64 |
|---|---|---|
| dev | `passes/quick-specialize/`, in one walk | `codegen/quick/`, which gives values registers |
| O3 | `passes/optimize/`, in rounds, and the smaller passes beside it | `codegen/optimizing/`, through two more IRs |

Either generator may leave a function to a third, `codegen/baseline/`, which compiles it in one pass. All three have one ABI, one linker and [one theorem](codegen/specs/Program.antt), so their code can be mixed.

Each preset has its own specializer, since one for both is slower. A dev build's specializes, inlines and folds in one walk, on a budget for each function. O3's is a step of `passes/optimize/` that only copies, by a plan for the crate or the program.

| Folder | What it has |
|---|---|
| `build/` | Runs those stages. Start here. |
| `passes/` | The passes over MIR, with the theory that they share. |
| `codegen/` | The three code generators, what they share, and the crate that calls them. |
| `x86/` | x86-64's instructions, their bytes and the assembler. |
| `abi/` | Layouts, the tables that generic code reads, and foreign calls. |
| `object/`, `link/`, `runtime/` | Object files, the linker, and the code that every executable has. |
| `refinement/` | What it means for machine code to do what its MIR does. |
| `bodies/` | Holds a crate's MIR, and picks the bodies that other crates may see. |
| `fallback/` | Names a function that a pass gave up on, with the pass and its reason. |
| `hooks/` | Empty functions, by which O3 shows each version of a function to [a profiling tool](../../tools/frames/README.md). |

## Choosing a preset

The baseline generator shares one copy of each generic function, so its code is slow. A dev build, which is the default, specializes that code and gives it registers, for little more build time. Its *fuel* bounds how much it copies. `--baseline` uses that generator alone, for bootstrapping and testing the compiler.

```python
rattle_binary(name = "app")
```

- **A proved program is compiled whole, by its verdict,** and has the backend's theorem, unless it calls foreign code. [The specializer's README](passes/quick-specialize/README.md) says how that is proved.
- **With `proved = False` it is compiled a crate at a time,** by the steps below. No theorem covers those.

