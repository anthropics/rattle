# What the model claims

Whatever a real system does, some run of `x86 cfg` does too, up to the first stuck state or failed assumption, if `cfg` is valid and, apart from its profile, true of the system. The run has the same

- registers and status after each instruction or delivery (but for values that A38 excuses),
- instructions,
- port and device events,
- and RAM whenever every processor is stopped and all stores have landed.

Its clocks follow the system's counters, a little behind or ahead where RDTSC runs out of order (28), and no order is claimed between their ticks and port or device events. `Chip/Claim`, Statement below and the end of Start state this in full, in prose.

Numbers in parentheses are entries of `MEMORY.md`.

## Main limits

- **Tested, not proved.** The tests on chips ran on server parts only and left out the newest extensions. They are not part of this repository, whose checks miss most wrong results of instructions.
- **Not free of errors.** Like any model of this size it has bugs and lacks cases, and the claim is false where one shows.
- **One-sided.** The model also allows runs that no chip has, so a program that refines another in the model need not match it on a chip.
- **Silent on side channels.** It says nothing of timing, caches, power or speculation, and a processor's requests do not bound what a chip touches. A value that the model leaves free may depend on secrets, so a statement about two runs carries over only if it holds of every pair.
- **Starts from a state that no program can read.** A proof must assume what is under way and, unless software has just emptied the caches, what is cached. It must cover every value of what processors remember (`Chip/Claim`, Statement, A27).
- **Ends where a processor is stuck.** Device memory, transactions and code that changes without serializing are examples (`COVERAGE.md`). On Intel that includes any code that another processor or a device wrote since this one last serialized (SDM 3A §11.1.3). If only user code is stuck the rest goes on, under A42 and A43, which is not tested.
- **Ends where an assumption fails.** A1 to A49 below are stronger than the manuals, and set aside machine checks, system management mode and chip bugs. A process can aim at these rows to end the claim, so it does not show that a kernel confines hostile code.
- **False in rare runs.** A thing that an assumption lets pass unseen may be matched only in another order, state or outcome than the real one, so that later no run matches, as in an endless spin on an old value. We saw this in the model only.
- **Follows chips against a manual** in the cases that `COVERAGE.md` lists as narrower.
- **No progress.** The run is not claimed to be `Fair`, and `Fair` sets no deadlines (`THEOREMS.md`).
- **Not enough for stock Linux.** It runs code that is stuck, and relies on more than any valid profile gives.
- **Not enough to confine a guest.** A guest can always end the claim. A claim that starts after a processor tried to enter a guest may end at a later entry (`COVERAGE.md` has the cases). `GUESTS.md` adds the assumptions for guests.

## Map

This section is a guide and assumes nothing.

The claim is about Intel's processors from Haswell and AMD's from Zen, bare or virtual, with exceptions; many are untested (Scope). The profile says how chips behave where they differ. A configuration is held to one of two levels of evidence: `manual` starts from the vendor's manual, and `measured` also fixes what tests settled for a named family. Much software needs more than `manual` gives, and some more than either.

| Assumptions | Rows (numbers have gaps) | Software can break | `x86-user` cites | Subject |
|---|---|---|---|---|
| Accesses | A1–A10 | A3, A6 | A1–A5, A7–A10 | how loads and stores split, repeat, merge and reorder |
| Paging | A11–A19 | A16–A17, A19 | A11–A15, A18–A19 | walks, their marks, shootdowns, memory types |
| Code | A20–A21 |  | A20–A21 | fetching code that changes |
| System registers | A22–A26 | A22, A25–A26 | A22–A25 | MSR and clock accesses, counters, tracing, memory keys |
| Start | A27 | A27 |  | what earlier software left behind |
| Platform | A28–A35 | A28, A30–A35 | A28, A31, A34–A35 | devices, APIC, resets, machine checks, firmware |
| Hypervisor | A37–A41 | A37, A40 | A40 | how one outside the model shows |
| Stuck user code | A42–A43 | A42 | A43 | what it can still reach and change |
| Errata | A44–A49 | A45 | A44–A49 | defects, sound parts |

- **Kernels**, and other code proved on this machine, rely on every row. Software can try to make more rows fail than those shown, and ordinary code can meet defects.
- **Hosts** of virtual machines also rely on what `GUESTS.md` assumes.
- **User programs** proved in `../../x86-user` rely on its claim, on the rows it cites, and on what their system lists.

# Details

## Statement

`Chip/Claim` states the claim, about runs from a state `s` of the system. Three of its parts are here instead. They are not among the assumptions, and the last is the one exception to the paragraph Until of `Chip/Claim`. A fourth is at the end of Start.

**Virtual machines.** `Virt` records a history that a system does not show, so `s` takes it as follows.

- A processor in VMX root operation has `Virt.ofRoot` of its VMXON region, its active structures as it holds them, and memory as it sees it. Any other has `Virt.initial` with the system's GIF.
- Either has `pastUnknown` and `saveAreaUnknown` set if it ran VMLAUNCH, VMRESUME or VMRUN between its last RESET (not INIT) and `s`.
- One that starts in a guest which the system hosts, or stopped by a failed exit, counts as stuck. Without `Config.ValidVmx`, so does a kernel at any VMX instruction. SVM has no such condition, so a theorem has to assume, for example, that VM_HSAVE_PA exists and is each processor's own (`lacksMsr`, `msrScope`).

**Empty caches.** Under A27 the claim also holds with a processor's `tlb`, buffer, `readAhead` and `prefetched` empty, if it ran a MOV to CR4 that changed PGE, outside guests that the system hosts, and both of these hold. System management mode and a hypervisor outside the system count only by the writes to RAM that A35 and A37 keep in the run.

- The model cannot be stuck on that move or on what the processor ran since. Since the move it took no exception, interrupt or INIT, ran no SFENCE, MFENCE, VMX instruction or instruction that uses or names data in memory, and wrote no register in `Paging`.
- Since the move began, nothing has written or changed
  - a table of any level that its CR3 leads to,
  - RAM that these map at some address without no-execute,
  - a page of RAM that `Req.fetch` may read up to and including the first instruction after `s` that completes and always serializes in the model,
  - or any RAM if paging is off.

  A walk that sets a flag writes.

**Stuck user code.** The exception rests on how processors isolate user code and is not tested. If a processor is stuck in an instruction of user code, the others go on.

- The stuck one stands still in the run, and a device that the system does not have makes its writes to RAM and sends its interrupts, so the run is not `closed`. These are ones that user code, an entry to the kernel or an event could make.
- The claim goes on once that processor is as `s` asks and past outdated code, or at the latest when the kernel's first instruction starts, after any trap that the entry owes. That processor's part of the state is then taken afresh from the system. User code counts as stuck until then.
- `Virt` is kept, but forgets its branch records. `guestTlb`, what it read early and what a system does not show are as modelled user code and events could leave them.
- The exception does not cover a guest that the model runs.

## Scope

- **Covered:** Intel's processors from Haswell (small cores from Gracemont) and AMD's from Zen, bare or in a virtual machine, with no extension newer than the manuals listed under Sources in `../README.md`. A processor that reports a CPUID bit in `Feature.unknown`, or a feature that neither it nor a hypervisor provides, is not covered. Nor is a system where an unlisted feature works on only some of the processors that leave it unlisted, or any other that `Config.Valid` refuses, such as a part with LWP, or with AVX10 but AES turned off.
- **Tested:** only the server parts in `Chip/Chip` and a few like them.
- **Never tested:** Haswell, Broadwell, small cores and client parts.
  - We ran no chip on APX, AVX10.2, SHA512, SM3, SM4, AVX-IFMA, AVX-VNNI-INT8 and INT16, AVX-NE-CONVERT, CMPccXADD, MOVRS, the newer AMX instructions, VBITREV, VBMACOR and VBMACXOR, PREFETCHRST2, FRED, LKGS (on AMD the model follows the SDM, because the APM gives only its CPUID bit), NMI-source reporting, MWAIT without a monitor, LASS, Intel's address tags, enabled URDMSR and UWRMSR, RDMSRLIST, WRMSRLIST, WRMSRNS, or RDMSR with an immediate.
  - Nor did we test the effect of HRESET, PCONFIG, PBNDKB and most MSRs held by the platform, or the faults of AADD, AAND, AOR, AXOR and the enclave and Key Locker instructions.
  - Few cases ran port breakpoints, breakpoint masks, XSAVES of supervisor state or AMD's extensions to the interrupt controller.
  - Some corner cases ran on one vendor's chips or on none. `GUESTS.md` has the list for guests.

## Levels of evidence

A configuration is held to one of two levels of evidence. It is `Config.Valid` for a level if its profile allows at least that level's behaviours, and `Config.Exact` if it allows just those.

**`manual`** allows what the vendor's manual allows, less the assumptions below and in `GUESTS.md` and the rules that `COVERAGE.md` lists as narrower. Some of these come from tests. It adds behaviour that the vendor's chips showed beyond the manual. Its profile is the vendor's side of `Chip/Standing`, with no choice settled.

**`measured`** names the true family of every processor, which a hypervisor may misreport. Apart from `Vendor.chipFeatures`, it does not fix which features the processor has. A family can only narrow its vendor's profile, so a chip that departs from a rule or quirk where no choice allows it needs a change to `manual`.

- It settles what `Chip/Standing` lists as never or always seen on that family. A few rows, for what a hypervisor may carry out itself, stay open under a hypervisor in every profile (`showsBare`).
- Many named choices still stay as under `manual`: 96 to 136 of 341 on an Intel family, and 130 to 337 of 382 on an AMD one.
- It fixes most undefined results. Under `Choice.free` such a flag or result is any value. Without it, the value is the processor's own function of the operands and the old flags, which `Chip/Results` gives; `Chip/Standing` names the families that confirmed it. There is none for a failed RDRAND, or for CPUID above the last leaf under a hypervisor or at leaf 5 while MONITOR is off. Where VERW runs in an 8086 mode, ZF is as in protected mode.
- It gives RCP, RSQRT, VRCP14, VRSQRT14, VRCPPH and VRSQRTPH the exact values in `Chip/Estimates`, and the x87 functions those in `Chip/AmdFunctions` and `Chip/IntelFunctions`. These were fitted to outputs. Before it rounds, an x87 function errs by less than 7 parts in 2^68, or 14 for the logarithms and F2XM1 (`ChipResult.slack`). The x87 functions and the double-precision estimates were checked only on samples. The BF16 estimates stay the processor's own functions, within their bounds.
- Whether XSAVE and XGETBV count a component in its initial state as in use stays free, since chips decide it from history that the model does not keep.

In a sample of 104 million instructions from Ubuntu packages, each taken alone in 64-bit mode, we found more than one result for 9% under `manual` and for at most 0.011% on a named family. The sample leaves out system, far, I/O and segment-prefixed forms, and up to 1.4% of it never completed or was stuck. For the state at a fault we took 56 million memory instructions, made one instance of each form fault, and weighted it by how often the form occurs. We found more than one result for 3.7% on Zen 1, 2.0% on Zen 2 and under 0.02% on the others, and 21% never completed. These are lower bounds.

`measured` trusts our tests on chips.

- They ran on one to three parts of each family, in KVM guests and, for nine families, on bare metal, with few microcode and firmware settings. KVM guests may break A38 and, when the host pages, A41.
- Over a fifth of the settled entries rest on only one of two test suites, and almost three quarters have distinct cases from only one.
- Some answers of chips were set aside, as when the model is stuck, an assumption such as A38 covers them, a kernel or the test changed them, or the search for a run did not end. Many were sorted by class, and for a few the cause is inferred or unknown. They count neither for nor against a row, and "never", "always" and "none" in these documents and in `Chip/Standing` leave them out.
- Under the assumptions, `measured` takes the settled entries to hold bare or virtual, for every part of the family, the vendor's microcode that was current in December 2026 or later (some tests ran on older), every firmware setting and any number of threads per core.
- A fixed result is settled for a family on 20 distinct cases and none against, unless no case can reach it, and a race on 10,000 rounds. Reruns with other flags count, a row's instructions are counted together, and some cases were judged by hand. A test can only fail to show a race, and larger ones missed cases that were seen later. New cases overturned some fixed results too.
- A fixed result may fail rarely: one, now left free, did so once in 200,000 runs, and up to once in 1,000 beside a busy thread. On the nine families, under 5% of the settled entries rest on fewer than 100,000 runs. Without the runs that repeat a case, 85% rest on fewer than 100,000 and 43% on fewer than 1,000.
- Many rows were not tried in every mode, in kernel code or on two threads of a core. Zen 1 and 2 ran only user code, in guests.
- CPUID does not give the configuration of a guest: two guests named an older family, and most ran features that it did not list.

## What software relies on

Much software needs more than `manual` gives. A proof about it needs a profile without the choices below, from a family on which `Chip/Standing` drops them or as a further assumption.

### Open results

The manuals leave these open. A profile with the choice allows other results; one without it gives the usual value.

| Choice | Usual value | Needed by, for example |
|---|---|---|
| `sarFreesOverflow` | OF is clear after SAR by more than one | OpenBLAS loops |
| `outsideDomainFree` | F2XM1, FYL2XP1 and the trigonometric instructions treat an operand outside their domain alike on all measured chips | |
| `upperHalvesLost` | 64-bit code finds the upper halves of registers as if the narrower code had run in 64-bit mode, except that RSP's may be clear | Linux, signals of 32-bit processes |
| `legacyUpperHalvesLost` | the same for code that ran before long mode was turned on; a task switch clears them, but leaves them open under `taskEffectsFree`, under a hypervisor, or if it faults while it saves or loads | Linux, starting a processor |
| `initUpperHalvesFree` | INIT clears the upper halves of RAX to RDI | |
| `pagingOffLosesRegisters` | the general and vector registers from 8 on keep their values while long mode is off; a task switch that refuses a task descriptor or CR3 part-way (#GP or #TS) leaves R8 to R11 open in every profile | FreeBSD, switching to five levels of paging |
| `doubleFaultFrameFree` | a double fault saves the CS and RIP of the instruction that faulted | Linux, returning to a 16-bit stack |
| `framePaddingFree` | outside long mode, delivery pads the selectors it pushes with zeros | |
| `deadlineWriteInterrupts` | the deadline timer interrupts only once its deadline has come (errata ADL071, SPR124 and EMR120; below) | |
| `initLowered` | a command to lower INIT does nothing | NetBSD, OpenBSD |
| `syscallMsrHalfCounts` | FMASK accepts a value with its upper half set | FreeBSD, on resume |
| `free controlMove`, `free modeChange` | a move from or to a control register keeps the flags | KVM before Linux 4.15; iPXE, leaving protected mode |
| `cr3DropsUnused` | CR3 keeps low bits that the paging mode does not use | OpenBSD, which loads its PAE root first |
| `unsetCodesFree` | an x87 instruction keeps the condition codes that it does not set | clang's 32-bit comparisons |
| `fetchBitNeedsNxe` | without no-execute paging, a data fault is not reported as a fetch | |
| `faultSkipsBuffer` | a page can be used once the processor has stored its entry | |
| `nmiAfterSti` | an NMI waits for the instruction after STI, outside FRED and guests that the model runs (against APM 3 STI; not tested with NMIs from devices) | Linux, going idle |
| `fredDropsStiDelay` | under FRED, the return from an NMI just after STI restores the delay | |
| `apicErrorsFree` | the APIC's error register never shows an unaccepted message or a bad address, and no such refusal raises or disarms its interrupt, so software must cause none | Linux, starting a processor |
| `plainTrapsInexact` | for an unrepeated instruction on data, a data breakpoint traps exactly after loads and stores of its bytes, if only one address maps them, and DR6 names it | watchpoints under Linux (for plain accesses only Ice Lake settles the choices involved) |
| `systemTrapsInexact` | the same for system instructions, cache flushes of its bytes and delivery to the kernel | watchpoints under Linux |
| `debugTrapsInexact` | the same for the rest, such as repeated strings, gathers and the like that fault part-way, port breakpoints, task switches, bytes mapped twice, and a load of SS with the instruction after it, unless that faults | watchpoints under Linux |
| `kernelBranchStepFree` | outside FRED, stepping on branches counts a system call or return as single-stepping does, and no entry to a handler; INT in virtual-8086 mode under CR4.VME may go either way, and through a task gate under `taskEffectsFree` or a hypervisor | Linux, block stepping |
| `longBreakpointFree` | outside long mode, a breakpoint of length 8 matches as on the vendor's chips | |
| `trapReportFree`, `trapResumeFlagFree` | when no access came near watched bytes, DR6 names only code breakpoints that match (disabled ones under `disabledSlotsReported`), and the frame has RF as it was | |

Under `deadlineWriteInterrupts` a handler that arms the timer again may run for ever, and a deadline set while masked may be gone before it comes. Five Intel families at times interrupted at once when the new deadline was very far, and Sapphire and Emerald Rapids then dropped the deadline. All six were at times a little early.

### Orders that measured chips keep

`Chip/Standing` drops these on chips that never showed them. Each line says what then holds.

- `scatterOverlapReorders` (9): the highest overlapping lane wins, as x264 needs.
- `tearInsideWord` (3): an unmasked vector move or non-temporal store that starts at a multiple of 8 keeps each 8 bytes whole. Go's collector needs this and whole string elements, which Zen 3 is not credited with.
- `tornMoveTranslatesLate` (13): a torn wide move leaves nothing if it faults.
- `tearIntoBytes` (3): other torn accesses are cut only at the few places that entry 3 lists.
- `tearInsideLine` (2): an access is cut only at the end of a line, and a store also in its middle unless `storeTearsMidLine` is dropped too.
- `loadsReorder`, `storesReorder` (2, 8): the parts of an operand or frame are loaded, or stored, in one order. Neither this nor `tearInsideLine` covers accesses made byte by byte (3). This also leaves out BOUND, save areas (except the stores of FSAVE and FSTENV) and the frames of IRET, far RET and real mode.
- `laterFaultFirst` (8, 13): a fault waits for the earlier accesses of its instruction, and an operand is translated in rising order, perhaps twice.
- `nonTemporalLoadsReorder` (17): MOVNTDQA is an ordinary load.

It also drops `staleOwnCode` (37); tears, repeats, reorderings and optional accesses from entries 1, 3, 5, 6, 11 to 13, 32 and 39 to 41; and some ways to pass buffered stores from entries 25, 26, 34 to 36 and 39.

### Narrowings
