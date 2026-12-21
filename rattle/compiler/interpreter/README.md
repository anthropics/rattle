# An interpreter for MIR

This crate runs a MIR program once, with a seed deciding every choice that [the semantics](../../logic/semantics) leaves open. We use it to test lowering without a backend, as a reference for backends, and to find undefined behavior in programs that aren't proved yet.

```rattle
let mut program = Program::new(CompilationConfig::default());
program.add_function(id, "factorial", function);
println!("{}", program.run(id, &[21], &Options::new()));
```

```text
faulted: Overflow
  thread 0, in factorial at [4]: an assignment
```

`rattle interpret` does the same for a crate's `main`, and takes a `--seed`.

A position such as `[2, 4]` means the fourth statement inside the function's second, in whichever branch was taken.

The crate is proved safe, and `specs/Holding.antt` says what it keeps true of the handles and values that it holds. It isn't proved to agree with the semantics. The compiler trusts it to compute constants, and a program's proof is about the MIR that holds their values. `tests/` has most of the semantics' examples, ported by hand.

## Reading it beside the semantics

The folders of `src/` are named after the semantics' libraries, with memory under `machine/`, and each file names the one that it follows. Start at `machine.rt`, `denotation/frame.rt` and `denotation/expressions.rt`. Types and layouts come from `compiler/backend/abi/layout`.

There are no trees here. Where the semantics gives a node, the interpreter performs the operation or makes the choice at once.

## What it doesn't explore

Each run is meant to be one that the machine allows, cut off by `Options::limits`. But many that the machine allows are unlikely, and these never happen:

- A run on a target other than x86-64.
- A run with any argument or environment variable.
- A short or interrupted read or write, an interrupted sleep, or a refused map, remap or spawn, unless `Options::is_unreliable` is set.
- Any other failure of a read or a write on a standard stream.
