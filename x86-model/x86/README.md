# An x86 machine model

A small-step semantics for x86 machines with any number of processors. It is written twice: in Lean (`lean/`, the source of truth) and in AnTT (`antt/`, the same files and names except as `antt/README.md` lists).

An instruction denotes a tree (a `Prog`). A node is a request to the rest of the machine (translate this address, load these bytes, pick a number), with one subtree per possible answer. A leaf is the new registers (with the old RIP, if the instruction is to run again), an exception, a stop such as HLT, a switch between host and guest, or stuck, where the model stops describing the processor. Answering one request is one step, and steps of different processors interleave. What is not yet modelled is stuck, or in a few cases reads as any value (`docs/COVERAGE.md`). Device memory (so also the xAPIC and I/O APIC), memory types, machine checks and system management mode are not modelled.

    bytes ──decode──▶ instruction ──meaning──▶ tree of requests
                                                      │ one request per step
        processor 0   …   processor n−1  ◀────────────┘
        registers, TLB, APIC, the rest of its tree
              │                     │
              ▼                     ▼
           memory                platform
           ▲                     clocks, ports, shared MSRs, interrupt messages
           └── devices
    memory = bytes + for each processor and device, a store buffer and code fetched early

The claim, which is tested and not proved, is that whatever a real system does, some run of `x86 cfg` does too, up to the first stuck state or failed assumption. The configuration `cfg` fixes the processors, the RAM and the profile, which says how these chips behave where chips differ.

| Document | Contents |
|---|---|
| `docs/CLAIM.md` | The claim, its main limits, evidence and assumptions |
| `docs/THEOREMS.md` | What the theorems and `Fair` do not say |
| `docs/COVERAGE.md` | What is modelled, stuck, looser than a manual or narrower |
| `docs/MEMORY.md` | Where Intel and AMD depart from x86-TSO |
| `docs/GUESTS.md` | Virtual machines: assumptions, behaviour taken from chips, and open results |
| `docs/ERRATA.md` | Published chip bugs that the model leaves out |

## Theorems

Each is proved in Lean and in AnTT. The reference (`Theory/Ex86`) is x86-TSO on bytes, with non-temporal stores and SFENCE. It adds string stores, which reorder and repeat as the profile says. `docs/THEOREMS.md` has the limits of these statements.

| Statement | Says |
|---|---|
| `RunsAreEx86` | The reference follows the data accesses of a run, reordered as `Label.passes` allows, on bytes that no page walk or implicit update writes |
| `MemoryIsEx86` | The reference follows the memory system alone, on the same bytes; given two choices that both vendors allow, the memory system can do whatever the reference does |
| `Ex86IsTso` | On whole cells, the reference allows just what the published x86-TSO machine does |
| `ProfileMonotone` | A larger profile only adds steps |
| `SubsetMonotone` | If no device accesses memory, a machine with fewer instructions that is never stuck follows the infinite runs of the larger one |
| `InterpreterExact` | The interpreter takes exactly the steps of the machine |
| `EncodeDecodes`, `EncodingsDecode` | The bytes that the encoder writes or lists decode to the instruction |
| `EncodeComplete` | The encoder fails only if no bytes decode to the instruction |
| `EncodePortablyDecodes`, `PortableEncodingsDecode` | Portable bytes decode to the instruction on either vendor and with more features |
| `EncodePortablyComplete` | Portable encoding fails only if some extension of the base, real or not, has no bytes for the instruction |

## Reading order

Paths are under `lean/X86/`.

1. `Model`: the machine and the instruction set, put together.
2. `State/Regs`: the registers.
3. `Machine/Request`, `Machine/Prog`: requests, and trees of them.
4. `Machine/Memory`: store buffers and what orders them, for any type that names the processors (`Fin n` here, thread numbers in `../x86-user`).
5. `Machine/Processor`, `Machine/Label`, `Machine/Step`: one processor, what a step shows, and every step rule.
6. `Sem/Sem`: the monad that instructions are written in.
7. `Fetch`, `Cycle`, `Isa`, `Reset`: fetch, decode and run one instruction; add exceptions and interrupts; the state after reset. `State/Virt`, `Virt/Cycle`, `Virt/Supervise`: add guests.
8. One family: its part of `Syntax/`, then `Insn/General/BitOps` and its lines in `Decode/Map`, for example.
9. `Theory/Theorems`, `Chip/Claim`: what is proved and what is claimed.

Each directory uses only those above it, except that `Theory/Theorems` names the interpreter.

| Directory | Contents |
|---|---|
| `Base` | Words, sizes, addresses, total maps and transition systems |
| `Config` | What is fixed at start: processors, features, choices and profiles, chip results, vendor quirks |
| `State` | One processor's registers and interrupt controller, and the control structures and exit reports of virtual machines |
| `Machine` | Requests, memory, paging and its caches (`Guest/` adds a second page table, and the events that a host sees first), shootdowns, interrupts, timers, steps, and how runs begin (`Fresh`), end (`Outcome`) and make progress (`Fair`) |
| `Sem` | The monad of instructions, and how they reach registers, memory and the stack |
| `Delivery` | How interrupts and faults enter the kernel, and task switches |
| `Syntax`, `Arith`, `Msr` | The instructions; pure arithmetic; system registers by number |
| `Insn` | The meaning of each family, joined in `Instr` |
| `Decode` | How bytes are read. `Map/` has one table for each opcode map, derived from Intel XED (see NOTICE) |
| `Encode` | How bytes are written. The machine does not use it. A new line in `Decode/Map` needs a form in `Map/` |
| `Virt` | Virtual machines, as a handler around programs: `Vmx/` for Intel, `Svm/` for AMD |
| `Chip` | The processors covered (`Covered`) and measured (`Chip`), which choices each shows (`Standing`), their exact results, and the claim |
| `Theory` | The reference memory models (`Tso`, `Ex86`), the events of runs, and the statements |
| `Exec`, `Proofs` | The interpreter and the proofs; neither is part of the definition |
