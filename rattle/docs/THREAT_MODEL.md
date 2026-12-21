# Threat model

Given a correct trusted base, Rattle is designed so that you can trust a program without reading its proofs, even if their author is careless or looking for a shortcut. Proofs can't contain holes or add their own axioms, and specifications can't depend on `proofs/`.

You still need to review the contracts and specifications, including any `lemmas/` that they import. We don't defend against hostile source code, dependencies or build files, or against an attacker on the build machine. This page is a summary, and [the details](THREAT_MODEL_DETAILS.md) have the full assumptions and longer lists of known issues.

## What a verified build guarantees

Assuming that the trusted base is correct, every run of a verified executable:

- Has no undefined behavior, for any input and any thread schedule.
- Meets `main`'s contract, including never panicking if the contract says so.
- Terminates if `main` is total, no thread is starved, and Linux answers the runtime's calls. A system call may block, so a total program does no IO.

A verified program can still abort by running out of a resource, such as stack, heap or threads, and the backend's theorem allows a stack overflow at any call. This means that a program that overflows its stack immediately satisfies any contract, so you still need to run it to know that it makes progress.

We make no claims about time, memory usage or side channels, and a contract about IO describes a program's system calls rather than what ends up on disk. Rattle makes no guarantees for a program that's built without proofs, where even safe code can corrupt memory.

## What is trusted

- **AnTT**: We trust AnTT's kernel, elaborator and cache, along with our interface to them. Its kernel and elaborator are new, and no person has read the kernel line by line.
- **The front end**: Proofs are about MIR, so a bug in lowering source to MIR or in reading a contract means that we verify the wrong program or statement.
- **The definitions**: We trust the semantics of MIR, the program logic's definitions and the statements of our theorems, including [the backend's](../compiler/backend/refinement/README.md). We also trust the standard library's contracts, which are what rule out heap overflows, use after free, and double frees.
- **The machine model**: We trust our models of x86 and Linux, whose Lean version is tested (often on an emulated processor) but not proven to match real systems.
- **The driver**: We trust the code that invokes AnTT, acts on its answer and writes the executable.
- **The** `rattle` **executable**: The backend's source is verified, but the executable that you run is not, so we also trust [its bootstrap](../bootstrap/README.md) and the AnTT and musl libraries it links.
- **The build**: We trust Bazel, our build rules, their caches and SHA-256. If you tell Bazel to take prechecked proofs, you also trust whatever produced them.

The borrow checker and proof generator are not trusted, since AnTT checks their output.

### The machine

We assume an x86-64-v3 processor that our model covers and a kernel that behaves as Linux 6.18 intends. Nothing checks these assumptions at run time, and a program can break some of them itself. The main ones are:

