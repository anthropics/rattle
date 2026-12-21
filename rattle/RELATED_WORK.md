# Related work

Each entry names a work, and the idea that we take from it. `NOTICE` has the attributions and licenses for outside code.

## compiler/base

- rustc's `IndexVec` and the Zig compiler's data-oriented design: flat tables with typed indices.
- rustc's `DefPathHash`: the hash of an item's path as its id.
- rust-analyzer: spans that count from the start of their item.
- Fowler, Noll and Vo, *The FNV Non-Cryptographic Hash Algorithm*: the hash of a path.

## compiler/encoding

- Hutton and Meijer, *Monadic Parsing in Haskell* (JFP 1998): formats as parser combinators.
- Ramananandro et al., *EverParse* (USENIX Security 2019): an encoder and a decoder that are both proved against one reference parser.
- Aumasson and Bernstein, *SipHash: a Fast Short-Input PRF* (Indocrypt 2012): the default hasher.
- Collet, *xxHash Fast Digest Algorithm*: the checksum's four lanes, and its step of two products around a rotation.

## compiler/syntax

- McBride and Paterson, *Applicative Programming with Effects* (JFP 2008): the grammar's notation.
- Pratt, *Top Down Operator Precedence* (1973), and Clarke, *The Top-Down Parsing of Expressions* (1986): precedence climbing.
- Cichelli, *Minimal Perfect Hash Functions Made Simple* (1980): finding keywords by a perfect hash.
- The Zig compiler's syntax tree: one array, with a node's children side by side.
- rust-analyzer: typed views over an untyped tree, marks that become nodes, and an outline that leaves bodies out.
- syn: the shape of a use tree.

## compiler/syntax/expand

- The *Rust Reference*, "Macros by example", and Rust's RFC 3698: rules, fragments, hygiene and `derive()` rules.
- rustc's macro matcher: following every way through a rule at once, and refusing a fragment that isn't the only way on.
- Thompson, *Regular Expression Search Algorithm*: compiling a pattern to a program of forks and jumps.

## compiler/backend/passes/quick-specialize and compiler/backend/codegen/quick

- Swift's compiler: specializing as an optimization, over generic code that is compiled once.
- Johnson, Amini and Li, *ThinLTO: Scalable and Incremental LTO* (CGO 2017): a summary of each function.
- Tarjan, *Depth-First Search and Linear Graph Algorithms* (1972), and Kahn, *Topological Sorting of Large Networks* (1962): the order in which instances are finished and named.
- Demers, Keshav and Shenker, *Analysis and Simulation of a Fair Queueing Algorithm* (SIGCOMM 1989): loosely, how callees share fuel.
- Poletto and Sarkar, *Linear Scan Register Allocation* (TOPLAS 1999), and Wimmer and Franz, *Linear Scan Register Allocation on SSA Form* (CGO 2010): the allocator, and lifetimes over loops.
- Granlund and Montgomery, *Division by Invariant Integers using Multiplication* (PLDI 1994), and Lemire, Kaser and Kurz, *Faster Remainder by Direct Computation* (2019): division by a constant.

## compiler/backend/codegen/optimizing

- Our earlier compiler: the passes, their order, and the proofs that `NOTICE` names.
- Rideau and Leroy, *Validating Register Allocation and Spilling* (CC 2010): the check of an allocation. Only the paper was read.
- Cytron et al., *Efficiently Computing Static Single Assignment Form and the Control Dependence Graph* (TOPLAS 1991): where values merge.
- Cooper, Harvey and Kennedy, *A Simple, Fast Dominance Algorithm* (2001): the dominator tree.
- Granlund and Montgomery, *Division by Invariant Integers Using Multiplication* (PLDI 1994): division by a constant.
- Möller and Granlund, *Improved Division by Invariant Integers* (IEEE Transactions on Computers, 2011): 128-bit division.
- Ball and Larus, *Branch Prediction for Free* (PLDI 1993), and Wu and Larus, *Static Branch Frequency and Program Profile Analysis* (1994): rare arms, and the cost of a spill.
- Pettis and Hansen, *Profile Guided Code Positioning* (PLDI 1990): placing callees near their callers.
- Knoop, Rüthing and Steffen, *Partial Dead Code Elimination* (PLDI 1994): sinking loads of fields.
- Larsen and Amarasinghe, *Exploiting Superword Level Parallelism with Multimedia Instruction Sets* (PLDI 2000): packing neighboring operations.
- LLVM: three thresholds in `passes/expand`. The lowering's float sequences are those cited for `compiler/backend/codegen/baseline`.

## compiler/pool

- Polychronopoulos and Kuck, *Guided Self-Scheduling* (IEEE Transactions on Computers, 1987): threads claim chunks that shrink with the work that is left.
- Fang, Tang, Yew and Zhu, *Dynamic Processor Self-Scheduling for General Parallel Nested Loops* (IEEE Transactions on Computers, 1990): a shared list of open loops, each with a counter of its own.

## compiler/engine

- Mokhov, Mitchell and Peyton Jones, *Build Systems à la Carte* (ICFP 2018): correctness as agreement with a clean build, early cutoff, and the restarting scheduler.
- The red-green algorithm, as described in the Rust Compiler Development Guide and the Salsa book: a revision at which each result last changed, and one at which it was last verified.
- Bazel's Skyframe, as described in its documentation: a function that restarts may ask for several keys at once.
- Berger, McKinley, Blumofe and Wilson, *Hoard* (ASPLOS 2000): a heap for each thread, and a shared one that bounds what they keep.

## logic/semantics

- Haas et al., *Bringing the Web up to Speed with WebAssembly* (PLDI 2017): blocks, loops and exits by depth.
- Jung et al., MiniRust: the target's parameters, abstract bytes, and a pointer as an address with a provenance.
- Pestov, *Compiling Swift Generics*: witnesses as arguments.
- Xia et al., *Interaction Trees* (POPL 2020): calls as open operations, and recursion as their handler.
- Chappe et al., *Choice Trees* (POPL 2023): nondeterministic choice as a node.
- Ahrens, Capriotti and Spadotti, *Non-wellfounded Trees in Homotopy Type Theory* (TLCA 2015): infinite trees without coinduction, through AnTT's library.
- Memarian et al., *Exploring C Semantics and Pointer Provenance* (POPL 2019), and Lepigre et al., *VIP* (POPL 2022): exposed provenance, and the idioms that it has to allow.
- Kaiser et al., *Strong Logic for Weak Memory* (ECOOP 2017), and Dang et al., *RustBelt Meets Relaxed Memory* (POPL 2020): acquire and release as messages and views.
- IEEE 754-2019, and Rust's RFC 3514, *Float semantics*: float arithmetic, and a NaN's bits as a choice.
- Rust's `std::simd`: portable vectors with a fixed number of lanes, and masks.
- FIPS 180-4, *Secure Hash Standard*: SHA-256's rounds and schedule.

## compiler/backend/refinement

- Cho et al., *Sequential Reasoning for Optimizing Compilers under Weak Memory Concurrency*: a backend's proof sees one thread, whose memory changes only where it synchronizes.
- Lahav et al., *Making Weak Memory Models Fair*: fairness to writes.
- Sewell et al., *x86-TSO* (CACM 2010): a store buffer for each thread.
- Jones, *Tentative Steps Toward a Development Method for Interfering Programs* (TOPLAS 1983): rely and guarantee, for the parts of one instruction's access.
- The papers on CompCert and Concurrent CompCert: simulations, and relations between two memories.

## compiler/body

- Rust RFCs 1211, *MIR*, and 320, *Non-zeroing dynamic drop*: places, explicit drops and drop flags.
- Rust RFC 2025, *Nested method calls*: two-phase borrows.
- withoutboats, *Pinned Places* (2024): pinned references and fields as part of the language.
- The *Rust Compiler Development Guide*: the typed tree, method lookup and coercions.

## logic/sep, logic/types and logic/contracts, and their definitions

- Jung et al., *Iris from the Ground Up* (JFP 2018): resource algebras, invariants and ghost updates.
- Krebbers, Timany and Birkedal, *Interactive Proofs in Higher-Order Concurrent Separation Logic* (POPL 2017): a proof mode with named hypotheses.
- Jung, Jourdan, Krebbers and Dreyer, *RustBelt* (POPL 2018): the lifetime logic, a type's ownership and sharing, and delayed sharing.
- Dang, Jourdan, Kaiser and Dreyer, *RustBelt Meets Relaxed Memory* (POPL 2020): assertions and lifetime tokens that depend on a view.
- Vafeiadis and Narayan, *Relaxed Separation Logic* (OOPSLA 2013): an atomic whose messages carry resources.
- Matsushita and Tsukada, *Nola* (PLDI 2025): borrows and invariants that hold formulas, with no later modality.
- Gäher et al., *RefinedRust* (PLDI 2024), and its follow-up (OOPSLA 2026): ghost names for `&mut`.
- Ni and Shao, *Certified Assembly Programming with Embedded Code Pointers* (POPL 2006): stored specs as syntax, checked against one table.
- da Rocha Pinto, Dinsdale-Young and Gardner, *TaDA* (ECOOP 2014): logical atomicity.
- Jacobs, Bosnacki and Kuiper, *Modular Termination Verification* (ECOOP 2015): measures that cross modules and callbacks.
- Leino, Müller and Smans, *Deadlock-Free Channels and Locks* (ESOP 2010): obligations with levels.
- Hamin and Jacobs, *Deadlock-Free Monitors* (ESOP 2018): the test of a bounded channel.
- Reinhard and Jacobs, *Ghost Signals* (CAV 2021): termination of busy waiting under a fair scheduler.
- Dice and Kogan, *Hemlock: Compact and Scalable Mutual Exclusion* (SPAA 2021): the fair queue lock in the allocator's test.
- Lepigre et al., *VIP: Verifying Real-World C Idioms with Integer-Pointer Casts* (POPL 2022): the casts that the tests prove.

## compiler/interpreter

- Jung et al., *Miri: Practical Undefined Behavior Detection for Rust* (POPL 2026): an interpreter that finds undefined behavior, with a seed for addresses, schedules and weak memory.
- Fidge, *Timestamps in Message-Passing Systems That Preserve the Partial Ordering* (1988), and Flanagan and Freund, *FastTrack* (PLDI 2009): vector clocks, and forgetting accesses that a later one covers.
- Steele, Lea and Flood, *Fast Splittable Pseudorandom Number Generators* (OOPSLA 2014): SplitMix64.
- FIPS 180-4, *Secure Hash Standard*: the SHA-256 steps.

## compiler/backend/abi/layout

- rustc's rules for enum tags and niches, by way of `logic/semantics`.

## compiler/borrowck

- Rust RFC 2094, *Non-lexical lifetimes*, and Polonius: origins, loans and kills.
- rustc's borrow checker: which places conflict, liveness for drops, reborrows, placeholders, the bounds that a closure passes up, and the wording of errors.

## compiler/elaborate

- Maranget, *Warnings for Pattern Matching* (JFP 2007): checking that a match is exhaustive.
- Maranget, *Compiling Pattern Matching to Good Decision Trees* (ML 2008): choosing a match's arm by nested switches.
- Le Fessant and Maranget, *Optimizing Pattern Matching* (ICFP 2001): one switch for each run of arms, and reordering arms that share no value.
- Rust 2024's scopes of temporaries, and Rust 2021's closure captures.
- rustc's derived `Clone`: it only copies a type that has no parameters and derives `Copy`.

## compiler/backend/x86/assembler and compiler/backend/codegen/baseline

- The x86-64 instruction encodings, and the System V x86-64 psABI's argument registers.
- The instruction sequences that GCC and LLVM emit to convert between `u64` and floats, and to round ties away from zero.
- Boldo and Melquiond, on rounding to odd: a sticky bit keeps a second rounding correct.

## compiler/backend/link and compiler/backend/runtime

- The System V gABI, its x86-64 supplement and GNU's extensions: the ELF format, relative relocations, dynamic symbols, the build id and a process's first stack.
- Linux's system call numbers and flags, and its per-CPU variables: thread locals at one distance from a master copy.
- Drepper and Molnar, *The Native POSIX Thread Library for Linux* (2003): an ended thread's stack is kept for a later one.
- lld's output: which segments and sections to write.

## compiler/backend/abi/tables

- Pestov and McCall, *Implementing Swift Generics* (LLVM Developers' Meeting 2017): type metadata and witness tables that are built and cached at run time.
- Herlihy, *Wait-Free Synchronization* (TOPLAS 1991): one thread finishes another's operation.
- Bagwell, *Ideal Hash Trees* (2001): a tree that branches on a hash's bits.
- The *Rust Compiler Development Guide*: collecting instances from `main`, with a limit that catches polymorphic recursion.
- Lemire, *Fast Random Integer Generation in an Interval* (2019): scaling a hash to a range by multiplying.
