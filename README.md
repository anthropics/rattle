# Rattle 🦀
### Verified systems programming. From source code to machine code.

> **Research preview.** Rattle is an experimental programming language and verification toolchain. It is not actively maintained, and contributions are currently not being accepted.

**The idea is simple:** programs should not merely compile. We should be able to prove what they do.

Rattle explores what happens when systems programming, formal verification, and increasingly capable AI models come together.

## ⚠️ Before you dive in

Rattle is a research project, not a production-ready toolchain. It has not undergone a security audit and should not be used for deployment or verification of untrusted or malicious code.

If you're here to explore compiler design, dependent types, formal methods, or verified systems software, you're in the right place.

## What is Rattle?

Rattle is a Rust-like, dependently typed programming language designed around three goals:

- **Correctness:** Verify programs end to end, from their implementation down to the executable bytes running on the target processor. Memory safety comes by default, with a path toward functional correctness proofs for large systems. Assumptions about the execution environment are made explicit.
- **Fast compilation:** Aim for debug builds up to 10× faster than Rust, with fast incremental compilation and a target of less than 100 ms from editing source code to producing a binary.
- **Fast binaries:** Combine Rust-like expressiveness with low-level systems programming capabilities. Rattle includes a fully verified, self-hosted O3 backend designed to compete with LLVM O3.

We built Rattle to explore whether high-performance, general-purpose software can be developed with strong correctness guarantees and a relatively small trusted codebase.

We also believe formal verification will become increasingly important as LLMs write more software. As models become more capable, they could help mechanize proofs for increasingly complex implementations.

**The ambition: make proving software correct a practical part of building software, not an afterthought.**

## What's inside?

This repository contains three major components:

| Component | What you'll find |
|---|---|
| [`rattle/`](https://github.com/prabhu-kadode/rattle-pk/blob/main/rattle/README.md) | The Rattle language, compiler, program logic, standard library and examples. |
| [`antt/`](https://github.com/prabhu-kadode/rattle-pk/blob/main/antt/README.md) | AnTT, the dependent type theory and proof assistant used to write contracts and proofs. |
| [`x86-model/`](https://github.com/prabhu-kadode/rattle-pk/blob/main/x86-model/README.md) | A formal model of x86 processors and Linux processes, implemented in both Lean and AnTT. |

Three components, one ambitious goal: connect the program you write to the machine that executes it.

## How does it work?

Rattle functions can carry `requires` and `ensures` contracts, expressed in AnTT.

Consider a vector accessor:

```rust
#[total]
pub fn at(&self, index: usize) -> &T
    requires { index < length self.now }
    ensures { specs.IsAt self.now index result.now }
{
    unsafe { &*self.buffer.as_ptr().add(index) }
}
```

Notice something interesting: there is no bounds check inside the function.

Why? Because the caller must prove that the requested index is within bounds before calling it.

The compiler translates programs into MIR (Mid-level Intermediate Representation), where Rattle defines formal semantics and turns function contracts into proof obligations.

The compiler then lowers MIR into an x86 Linux executable through verified backends. Each backend must prove that it preserves the semantics of the original program.

There is one important limitation: the surface language itself does not yet have formally defined semantics. Therefore, the frontend translation from Rattle source code to MIR remains part of the trusted computing base.

The compiler is also [bootstrapped directly from AnTT](https://github.com/prabhu-kadode/rattle-pk/blob/main/rattle/README.md#bootstrapping).

For the full picture, see [the threat model](https://github.com/prabhu-kadode/rattle-pk/blob/main/rattle/docs/THREAT_MODEL.md).

## What can it actually do?

Enough to make compiler engineers, systems programmers and formal methods researchers curious.

### Rattle: Verified programs

- **[A verified compiler](https://github.com/prabhu-kadode/rattle-pk/blob/main/rattle/examples/exprc/README.md)** — Compiles a small expression language into x86 executables. Its specification is an interpreter, and its theorem establishes that when Linux executes the emitted bytes, they print the interpreter's result.
- **[A verified zlib](https://github.com/prabhu-kadode/rattle-pk/blob/main/rattle/examples/zlib/README.md)** — Decompresses whole files at approximately 1.5× the speed of libdeflate in a preliminary benchmark. Three implementations satisfy the same 500-line specification, including verified inline AVX-512 assembly.
- **[A verified ray tracer](https://github.com/prabhu-kadode/rattle-pk/blob/main/rattle/examples/ray_tracer/README.md)** — Connects proofs from physics over real numbers down to floating-point arithmetic, SIMD and threads. Its specification is proven to converge to the rendering equation, and preliminary results show competitive performance on millions of shapes.

### AnTT: Proofs at scale

- **[Nearly all of Lean's Mathlib](https://github.com/prabhu-kadode/rattle-pk/blob/main/antt/mathlib/README.md)** — More than 230,000 theorems translated into AnTT and checked.
- **[A Generalized Riemann Hypothesis proof](https://github.com/prabhu-kadode/rattle-pk/blob/main/antt/mathlib/README.md)** — An existing Lean proof based on Levent Alpöge's work with Claude, translated into 1.4 GB of AnTT proof terms and checked. The same checker used for Rattle programs can also handle large mathematical developments. This proof has not yet been peer-reviewed.

### x86: Modeling the machine

- **[Linux boots on the model](https://github.com/prabhu-kadode/rattle-pk/blob/main/x86-model/x86-examples/README.md)** — Boots Linux from reset to a shell on four processors. It can also boot another Linux instance inside a virtual machine.
- **[Real user-space applications](https://github.com/prabhu-kadode/rattle-pk/blob/main/x86-model/x86-examples/README.md)** — Runs applications including GCC, Python, Java with its JIT, nginx and Doom. Even Lean runs inside the model and checks a proof about the model while running on it.
- **[A verified compiler in Lean](https://github.com/prabhu-kadode/rattle-pk/blob/main/x86-model/x86-demo/README.md)** — Demonstrates a verified compiler for a small expression language against the formal processor model.

These are research demonstrations, not claims that every possible execution environment or application is fully verified.

## Getting started

Want to explore? Pick your starting point.

| Interested in... | Start here |
|---|---|
| Writing Rattle programs | [Build the compiler](https://github.com/prabhu-kadode/rattle-pk/blob/main/rattle/README.md#building-from-source) and read the [Rattle guide](https://github.com/prabhu-kadode/rattle-pk/blob/main/rattle/docs/GUIDE.md). |
| Learning AnTT | Read the [AnTT primer](https://github.com/prabhu-kadode/rattle-pk/blob/main/antt/docs/primer.md). |
| Working with AI models | Explore the [two Agent Skills](https://github.com/prabhu-kadode/rattle-pk/blob/main/skills), which follow the Agent Skills format. |
| Running binaries on the x86 model | Follow the [x86 model build instructions](https://github.com/prabhu-kadode/rattle-pk/blob/main/x86-model/README.md#building) and explore the [demo applications](https://github.com/prabhu-kadode/rattle-pk/blob/main/x86-model/x86-examples/README.md). |

## Security and trust: What should you believe?

Formal verification is powerful, but it is not magic.

A proof is only as trustworthy as the assumptions, definitions and tools supporting it.

Rattle and AnTT have known limitations, and there may be additional undiscovered issues.

**Neither should be used in production.**

Some important limitations:

1. **Trusted components:** Bootstrapping Rattle depends on AnTT, which is currently unverified and itself uses the Rust toolchain. Compiler theorems do not strictly carry over to the `rattle` executable because it statically links AnTT and musl.
2. **Machine assumptions:** Proofs end at a formal model of x86 and Linux. The correspondence between the model and real hardware/software is tested, not proved. The model assumes, among other things, that the processor and kernel have no bugs, no debugger is attached, and nobody (including the program itself) modifies its memory through `/proc`.
3. **Build integrity:** Verification does not defend against hostile build files or forged caches. Do not share AnTT or Bazel caches with untrusted people or jobs.
4. **Unverified builds:** Rattle makes no guarantees for programs built without proofs.
5. **Trusted scripts:** Scripts under `tools` and `tests` are intended for trusted input only.

For more details:

- [Rattle threat model](https://github.com/prabhu-kadode/rattle-pk/blob/main/rattle/docs/THREAT_MODEL.md)
- [AnTT trusted base](https://github.com/prabhu-kadode/rattle-pk/blob/main/antt/README.md#trusted-base)
- [Linux model assumptions](https://github.com/prabhu-kadode/rattle-pk/blob/main/x86-model/x86-user/docs/CLAIM.md)
- [Processor model assumptions](https://github.com/prabhu-kadode/rattle-pk/blob/main/x86-model/x86/docs/CLAIM.md)

**The goal is not to eliminate trust. It is to make the trusted parts smaller, explicit and easier to reason about.**

## Open research questions

There is still plenty of work to do. Some of the interesting questions include:

- **Effects:** Can system calls, panics and termination behavior be unified through an effect system in the surface language?
- **Readable contracts:** How can we make formal contracts understandable to developers who aren't familiar with AnTT?
- **Resource safety:** How can stack and heap bounds be expressed in contracts and carried through to the optimizing backend?
- **Liveness and constant-time execution:** How can we prove liveness and security properties involving timing and side channels?
- **Foreign function interfaces:** Can proofs be composed across languages instead of treating C function contracts as axioms?
- **Kernel development:** What additional work is needed for freestanding targets, hardware models and assembly stubs?
- **More platforms:** How can libraries be verified across multiple architectures and operating systems? Currently, Rattle supports x86-64 Linux without glibc.
- **Distributed systems:** How can verification scale beyond a single Linux userspace process to large distributed systems?
- **Incremental adoption:** How can Rattle integrate into existing Rust projects and ecosystems such as JavaScript, the JVM and .NET?
- **Tooling and package management:** How can the current Bazel-driven, monorepo-oriented setup evolve to support package management and broader adoption?

These are not just implementation tasks. They are open research problems.

## Acknowledgments

Rattle builds on decades of research and engineering across programming languages, formal methods, compilers and processor modeling.

We owe particular thanks to the communities and researchers behind:

- **Rust:** Rattle's syntax, type system, MIR and standard library draw heavily from Rust. The borrow checker follows Polonius, and its pinning design builds on withoutboats's work, particularly *Pinned Places* (2024).
- **RustBelt and successors:** Our program logic builds on Iris (Jung et al., JFP 2018), RustBelt (Jung et al., POPL 2018), RustBelt Meets Relaxed Memory (Dang et al., POPL 2020), RustHornBelt (Matsushita et al., PLDI 2022), RefinedRust (Gäher et al., PLDI 2024) and its follow-up (Gäher et al., OOPSLA 2026), and Nola (Matsushita et al., PLDI 2025).
- **Programming language semantics:** Our MIR semantics draw on MiniRust, Miri (Jung et al., POPL 2026), Interaction Trees (Xia et al., POPL 2020), Choice Trees (Chappe et al., POPL 2023) and VIP (Lepigre et al., POPL 2022).
- **Termination and deadlock freedom:** We build on Deadlock-Free Channels and Locks (Leino et al., ESOP 2010), Modular Termination Verification (Jacobs et al., ECOOP 2015) and Ghost Signals (Reinhard et al., CAV 2021).
- **Verified compilation:** Our backend proofs follow work on CompCert (Leroy, CACM 2009), Concurrent CompCert (Cuellar et al., Princeton TR 2020) and Sequential Reasoning for Optimizing Compilers under Weak Memory Concurrency (Cho et al., PLDI 2022).
- **Compilers and runtimes:** Our approach to generics takes inspiration from Swift, optimizations from LLVM, compiler data-oriented design from Zig, and allocator design from Mimalloc (Leijen et al., APLAS 2019).
- **Type theory:** AnTT implements Cartesian cubical type theory (Angiuli et al., MSCS 2021) with higher inductive types (Cavallo et al., POPL 2019). It also draws on cooltt, redtt, Agda, cctt and smalltt, with libraries following Lean and Mathlib.
- **Processor and memory modeling:** Our x86 model uses standard nondeterministic operational semantics based on Intel and AMD manuals, experimental synthesis techniques such as Stratified Synthesis (Heule et al., PLDI 2016), and the x86-TSO memory model (Sewell et al., CACM 2010).

For the complete references, see:

- [Rattle related work](https://github.com/prabhu-kadode/rattle-pk/blob/main/rattle/RELATED_WORK.md)
- [AnTT sources](https://github.com/prabhu-kadode/rattle-pk/blob/main/antt/docs/sources.md)
- [Third-party notices](https://github.com/prabhu-kadode/rattle-pk/blob/main/NOTICE)

## License

Copyright 2026 Anthropic PBC.

The code is licensed under the [Apache License 2.0](https://github.com/prabhu-kadode/rattle-pk/blob/main/LICENSE), except where a folder's `NOTICE` or license file specifies otherwise.

See [`NOTICE`](https://github.com/prabhu-kadode/rattle-pk/blob/main/NOTICE) for third-party attributions.

---

*Rattle is a research preview. The compiler may be fast, the proofs may be extensive, but the work is far from finished. That's the point of research.*
