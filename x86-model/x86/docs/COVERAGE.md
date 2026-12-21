# What the model covers

What is modelled, what is stuck, and where the model allows more or less than a manual. Numbers in parentheses are entries of `MEMORY.md`.

## Modelled

- **Modes:** 64-bit, compatibility, protected, virtual-8086 and real (without A20 masking).
- **Memory:** write-back memory, all paging modes, protection keys, address tags (Intel's LAM, AMD's UAI) and address-space separation (LASS).
- **Interrupts:** x2APIC, and Intel's FRED event delivery and user interrupts.
- **User instructions:** through AVX10.2, APX and AMX (with XFD). Bytes that only some processors accept may run or be invalid.
- **System:** control-flow enforcement in every mode, debugging, and the common kernel instructions and MSRs.
- **Virtual machines:** Intel's VMX and AMD's SVM, each with a second page table.

A device is any agent that loads, stores and interrupts. Memory types other than write-back, and device registers in memory, are not modelled.

## Stuck

User code gets stuck only by:

- reaching memory that is not write-back RAM, also through a host's second page table or, where the profile lets it be translated, an unselected lane (SDM 2 VMASKMOV);
- running under a page table that is not in such memory; outside guests, even one that is only cached or is for addresses that are never used (32);
- running code that changed without the synchronization that `MEMORY.md` describes;
- starting a transaction or calling a hypervisor outside the model;
- using Key Locker, MPX, the state that Zen 2 lists at bit 9 of XCR0 or a remote atomic (AADD, AAND, AOR, AXOR), or entering the kernel under FRED on AMD;
- running bytes that may belong to an extension that the model omits (`Decode/Unmodelled`);
- entering a user-mode handler on a shadow stack in long mode, or meeting a segment that only an SVM host can load;
- IRET under CR4.VME in a code segment that an SVM host left short, or SENDUIPI that notifies a wide target (below);
- running while an undefined breakpoint is enabled, or meeting unusual system tables in a few corners of interrupt delivery, call gates, port checks and task switching.

Kernel code also gets stuck by:

- disabling caches (CR0.CD, INVD), in a guest too, starting with CR0.CD still set from power-on, changing memory type ranges (MTRRs), or writing the definition of a power state;
- turning off or moving the APIC, reaching it through memory (xAPIC mode), giving its errors a vector below 16, or sending a message to a wide target other than all ones: from 2000000H on AMD, and on Intel from 7FFFH, or from cluster 7FFH;
- changing the time-stamp counter while a timer deadline is set;
- using enclaves, trust domains, AMD's table of page owners, trusted launch or system management mode;
- under `pagingSwitchNeedsIdentity`, turning paging on or off where the next address changes, or in a guest in the last bytes of a page while the host refuses the next one;
- entering 32-bit paging on Intel with the upper half of CR3 set;
- turning on tracing or sampling to memory, setting their status bits (55 and 62 of MSR 391H), triggers for tracing in DR7, a retired EFER bit (LMSLE, MCOMMIT), or FRED on AMD (Linux from 7.1 and Xen 4.22 turn it on where the chip has it);
- restoring MPX registers that are not zero;
- writing a bit of an MSR or of XCR0 that is not described, enabling state that CPUID lists with no size (PKRU in a Zen 3 guest), or overriding forced aborts of transactions;
- switching tasks under CET on AMD (errata 1226 and 1227);
- switching tasks while the new task's descriptor changes or differs under the new CR3, but for its busy bit;
- a few corners of switching paging, entering a guest and programming the APIC.

Kernel code of a host or its guest also gets stuck by:

- storing to memory that the processor has leased for a guest (`Lease`; Xen edits the list of EPT pointers, and KVM may set a request in a virtual-APIC page just as its guest starts to use it);
- placing a control structure outside RAM or over another, loading a VMCS that reads as launched, or marking a changed part of a VMCB clean;
- entering or leaving a guest, or switching EPT by VMFUNC, without a flush that `GUESTS.md` asks for;
- on a processor that tried to enter a guest before the run began (`Virt.pastUnknown`):
  - resuming that guest by VMRESUME,
  - entering a guest under EPT before INVEPT of all contexts,
  - or entering any guest on AMD before writing VM_HSAVE_PA or without TLB control 1 at the first VMRUN

  (KVM on Intel repeats this flush on a running host; Xen, and KVM on AMD from Linux 6.12, do these steps once, when they load);
- giving a guest encryption, sub-page permissions or a virtual APIC timer.

On Intel, also by:

- entering a guest with a control in `VmxControl.checkedOnly` (such as PASID translation, HLAT and tracing by guest-physical address) or in neither it nor `VmxControl.modelled`, or with a reserved control that went unchecked or is clear though its default is 1;
- entering one with a TPR below the threshold in shutdown, an MSR list above the recommended length, a CS that is unusable or 64-bit data, an EFER field that the last exit left at odds with the guest's mode, a step held after MOV SS while instructions are not stepped, an event left over from a transaction or an enclave, or a wait after an enclave;
- using the APIC-access page as an EPT table, or without EPT as a page table, or setting reserved bits in a pointer to a posted-interrupt descriptor;
- in a guest, a locked write that goes to the virtual-APIC page while bus locks exit or trap, or pointing an entry, with no flush, at a page table whose address is too wide for EPT (`GuestTlb.marksBeyond`);
- a WRMSRLIST write to the virtual APIC that exits afterwards;
- INVVPID by address in a host without PAE, which may leave a 2 MiB page on Sapphire to Granite Rapids.

On AMD, also by:

- entering a guest that fails `Vmcb.runnable` (such as caches off, an ASID out of range, an odd CS, or paged real mode with page faults not intercepted), has reserved bits in the controls of its VMCB or contradictions in it (`oddVmcb`), or intercepts SMI on a bare processor before firmware has locked it, or while a load of SS holds back a debug trap;
- VMRUN with virtual counters or sampling, with a bit that the APM reserves in the word of the VMCB that turns on nested paging, on a processor with FRED, or with nested paging where CPUID gives guest-physical addresses a width above the physical one or below the reach of the host's tables (`Vmcb.plainGuestWidth`);
- VMLOAD of a TR or LDTR whose type expands down, or under `oddVmcb` of any wrong type;
- locking or disabling SVM, or running its instructions or INVLPGB with an ASID under a hypervisor while it is off;
- injecting a software interrupt on a processor that does not save the next RIP;
- using AVIC's page other than as APM 2 §16.3.2 asks and kernels do, or reserved values in its tables;
- in a guest, clearing EFER.SVME, writing a scaled time-stamp counter on a processor with TSC_ADJUST, faulting after a bus lock that the host counts, exchanging with AVIC's page while bus locks are counted or trapped, or under `oddAvic` meeting odd values or a debug trap at an AVIC exit.

## Looser than a manual

Allowing more is safe for the claim, but may block a proof. `GUESTS.md` has the list for virtual machines.

Memory accesses:

- Zen 5 may split and repeat accesses more than a halved data path needs (2, 5).
- A scatter lane above a fault may be stored twice (9).
- A scan may load past its end, up to its count, and a scan or a cut copy may trap on a watched byte there. A cut copy or fill may mark pages dirty as far (11).
- The copies of ENTER or a call gate may pass pushes they overlap (13).
- A non-temporal store may pass an older store to other bytes, also of its own line. Its processor may read it while it is buffered (14, 15).
- Torn non-temporal stores may be single bytes (15).
- MOVNTDQA on an unmeasured AMD chip may load any value (17).
- A repeated copy near the point where addresses wrap may count as mapped twice (40).
- An MWAIT that watches memory leaves MONITOR armed, as does a switch of tasks on AMD. Only a write that entry 42 counts is sure to end the wait.

Paging, code and system tables:

- Only some MSR writes serialize. One to EFER or PAT, and IRET to a task, change paging before they do (23).
- AMD faults may use stale upper entries. Faults need not drop anything unless they are raised (33). A page fault that no lookup gave, as at ENCLU, need not drop anything.
- Under `controlsKeepTlb` and `keysKeepTlb`, or a hypervisor, only the invalidations that both manuals promise are made (36). On AMD MOV to CR3 in compatibility mode may keep translations if bit 63 of its register is set (against APM 1 3.4.5).
- The top entries of PAE paging are loaded in any order. Intel's may be read again at any time, and TLBSYNC need not wait for other processors' non-temporal stores (36).
- Under `patchUndefined` any code that another changed may be stuck until the processor serializes (38).
- A halted processor may still walk and mark the tables that it holds (32).
- A descriptor may change between its read and its mark (39). SENDUIPI reads its table entry in bytes, in any order.

System registers:

- Counters (on bare Intel parts mostly within their width), and MSRs that are not described or not held by the platform, read as anything. A chip with two kinds of core, or one of AMD's, may have counters that CPUID does not list, and under a hypervisor on AMD RDPMC may always fault.
- Any access may fault to an MSR that is not described, or to most of those for branch records, tracing, sampling, power limits and cache partitions (`MsrRule.inert`). So may a write to a machine-check register, unless it clears a status or enables a bank, a change to an optional bit (Xen and the BSDs set some without a handler), and XRSTORS of trace, branch or power state.
- Two reads of the time-stamp counter on one processor may be equal (28).
- Enabling AVX-512 state on AMD may clear bits 256 to 511 of any of the first 16 vector registers.
- Leaving long mode may lose R16 to R31 if XCR0 enables them (against APX 3.1.4.1.2).

Interrupts and faults:

- An interrupt from an external controller such as the 8259 arrives with its vector, also while software disables the APIC or masks LINT0 (against SDM 3A 13.4.7.2 and APM 2 16.3.1), and cannot be withdrawn.
- Interrupts of different kinds, such as NMI and INIT, may be taken in any order; only `Fair` ranks them. ICR reads as any value of its defined bits. An interrupt that a disabled APIC sends itself may come twice.
- In every profile the APIC timer may fire between the new vector, mask and mode of one write to its entry. Under `lastCountFree` a count of 1 reads as 0, 2 or any negative value, and a write to the divisor may wrap it. On AMD a count at its initial value may read one more, so all ones may read 0. If deadline mode exists, an initial count of 0 reads as anything.
- A pending virtual interrupt need not fault on an unmeasured chip of either vendor.
- Under `nmiAfterSti` a pending NMI ends the delay after STI for other interrupts too.
- INIT either ends a shutdown inside an NMI handler (AMD's rule) or is dropped (Intel's). It may mask user interrupts and drop their requests and vector. It may clear the CET registers, on Intel also the base for SWAPGS (against SDM 3A 12.1) and on AMD also XSS.
- With user interrupts on, a double fault, a #GP marked external or a page fault on the user posted-interrupt descriptor may keep RF. So may any other fault but #DB in 64-bit user code while an unmasked one is pending. A faulting XSAVES may turn notifications off, and one that skips their state may leave them on.
- CFCMOV with a false condition may skip its single step in every profile (APX 4.2.8). Under `kernelBranchStepFree` INTO counts as a branch even if it is not taken. A stepped MSR write that flips DEBUGCTL.BTF may trap or not.
- An instruction that faults part-way may lose the data breakpoints that its finished part hit.
- With AMD's tags on, the top bits of CR2 are free for an access across 2⁵⁶, and under `faultTagFree` for every address. A page fault on the bitmap of URDMSR may be #GP.
- A switch to a 16-bit task may load FS and GS again. Under `taskEffectsFree` or a hypervisor, a switch into a stepped task may trap at once, on Intel only after a load of SS or over INT when branches are stepped. Under CET a fault on a segment of a new task may count as one from the kernel on the shadow stack.
- Under FRED, shadow-stack pushes may pass LASS with the old AC flag.
- Under `faultClearsRf` faults may save RF as 0 with no task switch, such as any #GP, or #AC outside long mode. In every profile a fault in a new task may save RF as that task loaded it, and one during a delivery may keep RF while CR0.TS is set outside long mode.
- A task switch need not check the level of a data segment and may clear the upper half of CR3. Its trap may set bit 11 of DR6, losing a reported bus lock. An IRET to the selector in TR may fault and leave any values in the registers and CR3. Under `taskEffectsFree` or a hypervisor the switch takes the looser manual on both vendors: it may save CR3 and LDTR, a jump may clear NT, and a return from above level 0 may clear VM.
- RF is free when an MSR-list instruction stops part-way. A shutdown may set it.
- An event frame may fault at a tagged address.

Single instructions:

- Both vendors take the looser manual for the length of UD0 and UD1.
- PF is free after BSF and BSR, and CF after TPAUSE and UMWAIT, even if the deadline has passed.
- Outside 64-bit mode a near CALL to a bad target may pop the shadow stack (against SDM 2 CALL).
- Any MMX instruction may ignore CR0.NE, as SSSE3 does.
- An approximation that was not measured is any fixed function within the error bound. It need not be monotonic, nor be Intel's reference function for VRCP14 and VRSQRT14. Outside the domain of an x87 function it is any value.
- On AMD an x87 function may be off by 1.5 units unless it rounds to nearest, and the domain of FYL2XP1 is that of APM 1 6.4.5, which is smaller than that of APM 5.

## Narrower than a manual

Here the model follows what processors do, or a manual, though a manual allows or states something else, and no profile adds the manual's reading. Cases where a choice adds it are not listed, nor are misprints. Cases may be missing, and each is a bug in this list or in the model. The rows are summaries, and the definitions may allow more in corners. They are not assumptions: if a covered processor does what the model has no run for, the claim is false of it, unless an assumption covers the case or the model is stuck.

### Encodings

- **N1.** A reserved bit of an immediate, or VEX.L on a scalar instruction, is ignored or, as printed, invalid, and does nothing else (SDM 2 ADDSS calls the second unpredictable).
- **N2.** A prefix that an instruction does not use acts as on the vendor's chips, which mostly ignore it (SDM 2A 2.1.1 calls it unpredictable). F2 repeats MOVS, STOS, LODS, INS and OUTS as F3 does (APM 3 1.2.6 is silent). On AMD F3 turns LOOPNE into LOOPE and F2 does the reverse. Its 16-bit MOVSXD reads 4 bytes (APM 3 says only that 16 bits are copied).
- **N3.** The last prefix of a group wins, but LOCK does not displace F2 or F3, nor they LOCK. In 64-bit code CS, DS, ES and SS displace nothing, though they may with AMD's address tags on. REX before another prefix does not bar VEX, EVEX or REX2 (the last not run). LOCK is invalid on a form of ADD and the like that only reads memory (SDM 2 LOCK says it may be).
