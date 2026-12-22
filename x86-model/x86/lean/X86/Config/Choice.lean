




  -- ## Addresses and segments
  -- ## Alignment
  -- ## Branch tracking and transactions
  -- ## Breakpoints
  -- ## Changes of width
  -- ## Code fetched early
  -- ## Control registers and paging modes
  -- ## Delivery
  -- ## Descriptors and segment loads
  -- ## Disabled state
  -- ## Doubtful encodings that run
  -- ## EPT and the virtual APIC
  -- ## Far transfers
  -- ## Gathers, scatters and tile moves
  -- ## INIT and the APIC
  -- ## Integer instructions
  -- ## Invalid and overlong instructions
  -- ## Late and repeated translations
  -- ## MMX
  -- ## Nested paging and AVIC
  -- ## Order and repeats of the accesses of one instruction
  -- ## Other system instructions and registers
  -- ## Page walks and cached translations
  -- ## Partial and masked operands
  -- ## Reserved bits of an encoding
  -- ## Save areas
  -- ## Shadow stacks
  -- ## Shootdowns and startup signals
  -- ## Single steps, held traps and the resume flag
  -- ## Stack and near calls
  -- ## Store buffers
  -- ## Strings and ports
  -- ## SVM entries
  -- ## SVM intercepts and exits
  -- ## Tasks
  -- ## Tearing
  -- ## Timers in guests
  -- ## Vector arithmetic
  -- ## Virtual machines
  -- ## Virtual-8086 mode and virtual interrupts
  -- ## VMX entries
  -- ## VMX exits
  -- ## What drains the buffer or serializes
  -- ## x87
  /-- #VMEXIT reads the host's descriptors again. APM 2 15.6. -/
  /-- 32-bit code in virtual-8086 mode is stuck. APM 2 Table 1-1, against 15.5.1. -/
  /-- A 128-bit VEX masked store writes lane 0 and starts over. APM 2 7.4.3. -/
  /-- A 16-bit CALL saves all of EIP on the shadow stack, against SDM 2A CALL. -/
  /-- A 16-bit overflow or underflow that faults raises, or not, what it would if masked. SDM 2
  /-- A 256-bit VMOVDDUP reads only the lanes it uses. -/
  /-- A bit test accesses only the byte that holds the bit. SDM 2 BT. -/
  /-- A broadcast element is loaded once per lane. SDM 1 15.6.3, APM 2 7.4.3. -/
  /-- A call gate checks its target before it finds the new stack. -/
  /-- A CALL to a bad target checks its stack slot first. -/
  /-- A CMPXCHG that fails writes its register back. SDM 2 CMPXCHG. -/
  /-- A code breakpoint with a length is undefined, so stuck. SDM 3B 20.2.4, APM 2 13.1.1. -/
  /-- A command to lower INIT is sent as INIT. SDM 3A 13.6.1. -/
  /-- A comparison of strings stopped by a single step shows the flags it began with. -/
  /-- A compress or VEX masked store is first tried without its mask too, and a masked operand has
  /-- A compress with no mask stores as if under a full mask. -/
  /-- A data access faults on an entry that its own buffered store replaces. APM 2 5.5.3. -/
  /-- A data access past 4 GB wraps in a segment whose base is not zero. -/
  /-- A debug exception also reports disabled breakpoints that match. SDM 3B 20.2.3. -/
  /-- A debug exception keeps the hits that an earlier one left in DR6. SDM 3B 20.2.3. -/
  /-- A debug exception need not save RF as it is. -/
  /-- A debug exception without a bus lock sets bit 11 of DR6 to 1, against SDM 3B 20.2.3. -/
  /-- A descriptor at a refused address faults where it would count as missing. -/
  /-- A direct far transfer is not tracked. SDM 1 18.3 against 2A JMP. -/
  /-- A disabled APIC unmasks LINT0 and LINT1, against APM 2 16.3.1. -/
  /-- A double fault saves another address than that of the faulting instruction. -/
  /-- A far CALL pushes in the old mode, unless through a gate. SDM 2 CALL. -/
  /-- A far RET cuts the length that it releases to the width of the old stack. -/
  /-- A far RET reads the outer stack before the code descriptor. -/
  /-- A far target is checked before it is cut. SDM 2 JMP, RET, IRET. -/
  /-- A fault for a bad stack or a refused table entry names a selector or nothing, and one for a
  /-- A fault for a non-canonical handler stack is not marked as external. APM 3 INT. -/
  /-- A fetch faults on a walk made any time since serializing. SDM 3A 5.10.4.3. -/
  /-- A field of a save area just past the end of the address range is accessed with the one before,
  /-- A fine estimate of a power of two need not be exact. APM 4 VRCP14PD. -/
  /-- A frame on the shadow stack is checked and stored one slot at a time, downwards. -/
  /-- A gate obeys or ignores AC when it pushes, and under `gateCopiesAsCallee` reads parameters
  /-- A gate to a 16-bit stack loads more than SP. SDM 2 and APM 3 CALL, INT. -/
  /-- A gather or scatter that faults clears the mask below the fault. -/
  /-- A gather or scatter that faults clears the unused bits of its mask register. -/
  /-- A gather that faults at once clears its destination above the vector length. -/
  /-- A gather that faults clears its vector mask above the vector length. -/
  /-- A gather that faults clears the unused part of its destination or mask. -/
  /-- A gather that faults rewrites every lane of the mask as all ones or zero. -/
  /-- A gather that faults rewrites the selected lanes of the mask and clears the rest. -/
  /-- A gather, scatter or tile move tries lanes or rows above a fault. -/
  /-- A host that changes a guest's CR0.WP must flush, or is stuck. APM 2 15.16. -/
  /-- A host that changes a guest's paging controls must flush, or is stuck. APM 2 15.16. -/
  /-- A kernel access that nested paging refuses under GMET or SSS is reported as a user access.
  /-- A load combines bytes from its own buffer with bytes from memory. APM 2 7.2. -/
  /-- A load of SS does not hold back a code breakpoint. -/
  /-- A load of SS just after another delays interrupts. SDM 3A 7.8.3. -/
  /-- A load of SS just after STI delays interrupts. SDM 3A 7.8.3. -/
  /-- A load runs before the page walk of an older access. APM 2 5.4.2. -/
  /-- A masked access checks both ends against the segment before any page. -/
  /-- A masked access is first tried without its mask. -/
  /-- A masked access reports any of its bytes that faults. -/
  /-- A masked shift of words reads its inactive lanes. SDM 2 PSLLW. -/
  /-- A masked store first checks its first and last active byte. -/
  /-- A MASKMOVQ that faults keeps the x87 state. SDM 3A 7.5, APM 2 8.1.2. -/
  /-- A misaligned access of up to 8 bytes tears inside a cache line. APM 2 7.3.2. -/
  /-- A misaligned lock inside a line counts as a bus lock. APM 2 7.3.3. -/
  /-- A misaligned save area raises #AC if checking is on. SDM 2 FXSAVE. -/
  /-- A missing ENDBR faults before an instruction that is too long. -/
  /-- A missing MSR in a list to load shuts the processor down. Intel erratum CML028. -/
  /-- A move from a tile row ignores X. -/
  /-- A move of CR8 runs with both LOCK and REX.R. APM 3 MOV CRn. -/
  /-- A move of DR4 or DR5 is intercepted as one of DR6 or DR7. -/
  /-- A narrow stack or a change of code width keeps the upper half of RSP where chips clear it, or
  /-- A near CALL stores to its two stacks in any order. A near RET or INCSSP may report the fault
  /-- A near CALL to a bad target pushes before it faults. -/
  /-- A near RET checks its target as soon as it pops it. -/
  /-- A non-temporal load passes older loads. Memory keeps no old values, so it returns any value.
  /-- A null segment may be saved in a VMCB other than as it was, without attributes, or cleared. -/
  /-- A null selector keeps the old base. APM 2 4.5.1 and 4.5.3. -/
  /-- A page fault of CLZERO names the addressed byte. APM 3 CLZERO. -/
  /-- A page fault's fetch bit is undefined unless EFER.NXE is set. APM 2 8.4.2. -/
  /-- A page walk misses its own processor's buffered stores. SDM 3A 11.1.2.2, APM 2 7.3.1. -/
  /-- A partial remainder need not clear the quotient bits. SDM 2 FPREM, FPREM1. -/
  /-- A pending virtual interrupt faults in virtual-8086 mode under CR4.PVI alone. -/
  /-- A pending virtual interrupt faults outside virtual-8086 mode under CR4.VME alone. -/
  /-- A pending virtual interrupt faults under the CR4 bit for the mode. SDM 3B 23.3.2, 23.4. -/
  /-- A POPF, IRET or handler refused to virtual-8086 code makes or skips its stack reads and its
  /-- A port breakpoint without CR4.DE is undefined, so stuck. SDM 3B 20.2.4, APM 2 13.1.1. -/
  /-- A port map that starts at E000H or above is refused. SDM 1 20.5.2. -/
  /-- A processor ends its part of another's INVLPGB before its own stores reach memory.
  /-- A processor keeps prefetched code when it ends its part of an INVLPGB. APM 3 INVLPGB. -/
  /-- A processor that has run another virtual processor of the guest needs a flush under xAVIC,
  /-- A read of TPR or PPR passes a MOV to CR8. SDM 3A 13.8.6.1. -/
  /-- A redirected INT n reads its vector as an explicit access, at user or kernel level. -/
  /-- A refused VMRUN may or may not have loaded the guest's CR2 and DR6, and entered or left long
  /-- A refused VMRUN that saves nothing keeps the cached copy of the VMCB. APM 2 15.15. -/
  /-- A refused VMRUN writes state back like any exit. APM 2 15.5.1. -/
  /-- A register above 15 names a tile row. APX 3.1.2.3.3 against ISE 3.6. -/
  /-- A repeated string instruction goes on after it is overwritten. -/
  /-- A reserved immediate bit of CMPPS raises #UD. SDM 2 CMPPS. -/
  /-- A reserved immediate bit of ROUNDPS raises #UD. SDM 2 and APM 4 ROUNDPS. -/
  /-- A reserved immediate bit of VGETMANT raises #UD. SDM 2C VGETMANTPD. -/
  /-- A reserved immediate bit of VMINMAX raises #UD. AVX10.2 11.2. -/
  /-- A reserved immediate bit of VPCMP raises #UD. SDM 2C and APM 4 VPCMPD. -/
  /-- A reserved immediate bit of VRANGE raises #UD. SDM 2C VRANGEPD. -/
  /-- A restore keeps 57 bits of an x87 pointer without five-level paging. -/
  /-- A restore without tile data that faults resets fields that it was to load. -/
  /-- A return to a 16-bit stack loads more than SP. SDM 2 RET, IRET. -/
  /-- A return to an outer level makes null a segment that the 8086 modes left usable under a null
  /-- A return to an outer level makes such a segment unusable and keeps its selector. -/
  /-- A save area and its header are checked in any order, except by XSAVES and XRSTORS. -/
  /-- A save of x87 state skips its reserved bytes, or writes anything there.
  /-- A save stores zero for the upper half of the x87 data pointer, as may happen after an x87
  /-- A segment that a transfer makes null keeps the old base. -/
  /-- A shadow frame cuts the return address to the size of the pushes. -/
  /-- A shadow stack that is already aligned to 8 is padded with four zero bytes. SDM 2A CALL. -/
  /-- A shadowed MOV to CR8 writes four bytes. SDM 3C 32.3. -/
  /-- A shift of memory by zero does not store. Neither manual says. -/
  /-- A signalled vector goes before a later, higher one of its class, against APM 2 16.6.4. -/
  /-- A single-step trap held back by a load of SS follows INT or SYSCALL into the handler. -/
  /-- A software interrupt injected after MOV SS takes a pending step into its handler.
  /-- A stack selector in a task is read with its whole slot. APM 3 2.5.3. -/
  /-- A stale translation denies an access the tables now allow. SDM 3A 5.10.4.3. -/
  /-- A startup signal that arrives before INIT is taken is lost. SDM 3A 13.6.1. -/
  /-- A stopped x87 comparison reports no outcome. SDM 2 FCOM, APM 1 6.8.6.2. -/
  /-- A store wider than 8 bytes, or to a save area, that is made in pieces is made twice. APM 2
  /-- A stray 66, F2 or F3 prefix on `0F 01` is ignored unless another choice names the form. -/
  /-- A stray prefix on CLAC, STAC or an SVM instruction other than STGI and SKINIT is ignored. -/
  /-- A stray prefix on CLZERO is ignored. -/
  /-- A stray prefix on MONITOR, MWAIT, MONITORX or MWAITX is ignored. -/
  /-- A stray prefix on RDPKRU or WRPKRU is ignored. -/
  /-- A stray prefix on RDPRU is ignored. -/
  /-- A stray prefix on XGETBV or XSETBV is ignored. -/
  /-- A string element, or a byte of VPCOMPRESSB, is stored or copied again. SDM 3A 11.2.4.1. -/
  /-- A tagged address in SS raises #GP. AMD erratum 1453. -/
  /-- A taken conditional branch that ends its code segment raises #GP. AMD erratum 1499. -/
  /-- A target in narrower code of an outer level must be canonical. -/
  /-- A target in narrower code of the same level, and the stack pointer of SYSEXIT, must be
  /-- A task switch departs from what chips do where the manuals are open: what it saves, the
  /-- A text comparison sets its flags, and then faults on the operand it has read. -/
  /-- A tile load or store stops between rows for an interrupt. -/
  /-- A timer count of 1 reads as 2, 0 or negative, and a write to the divisor wraps it, against
  /-- A token above a frame must end an aligned block of 32 bytes. SDM 1 18.2.3. -/
  /-- A token with no frame must end an aligned block of 32 bytes. Intel erratum ADL036. -/
  /-- A torn access is cut inside a cache line too, not only where lines end. Without this,
  /-- A torn lane, or a torn access that `tearInsideWord` does not cover, is cut into bytes, not at
  /-- A torn move that starts at a multiple of 8 is cut into bytes, not 8 at a time.
  /-- A torn store is cut in the middle of a cache line. -/
  /-- A torn wide move stores some pieces before it translates others. SDM 3A 11.1.1. -/
  /-- A trap also reports a code breakpoint on the next instruction, unless RF is set. -/
  /-- A trap held by STI is taken, and one held by a load of SS survives a fault or a second
  /-- A VEX gather that faults after progress clears its destination above the vector length. -/
  /-- A violation on a guest's table gives #VE although the entry suppresses it. Intel erratum
  /-- A virtual event that is held back stops the exit for an idle HLT. APM 2 15.9. -/
  /-- A VM entry checks RIP against the widest addresses, not the guest's. SDM 3C 29.3.1.4. -/
  /-- A VM entry does not check the upper half of the secondary exit controls, against
  /-- A VM entry extends the top bit of a bounds directory's address over the equal bits above.
  /-- A VM entry that fails has loaded valid state, or written VPPR. SDM 3C 29.3. -/
  /-- A VM entry, even one that fails, clears the upper bytes of VTPR. SDM 3C 29.2.1.1. -/
  /-- A VM exit goes before #NM. SDM 3C 28.1.1. -/
  /-- A VMCB with reserved bits or contradictory state is undefined, so stuck. APM 2 15.12.3 and
  /-- A VMCS that is active at VMXOFF may be written at any later time, so stuck. SDM 3C 27.11.1. -/
  /-- A VMX exit under a VPID does not wait for buffered stores, nor does INIT in an SVM guest. -/
  /-- A VMX preemption timer of 1 never expires. Intel erratum SPR61. -/
  /-- A walk sets a flag in an entry while the processor's store to that entry is buffered. -/
  /-- A write to an APIC register does not wait for older stores. SDM 3A 13.12.3, APM 2 7.6.4. -/
  /-- A write to the reserved half of STAR faults, and of FMASK faults or is kept. SDM 3A 6.8.8. -/
  /-- A write-only MSR may accept reserved bits, against SDM 2D WRMSR. -/
  /-- AAA and AAS carry nothing from AL into AH. APM 3 AAA, AAS. -/
  /-- AAS tests all of AL. APM 3 AAS. -/
  /-- After a nested fault, the address still reaches its old page. SDM 3C 31.4.3.1 spares global
  /-- After a virtual notification of user interrupts, the next request waits for a later
  /-- After a write to the time-stamp counter, the preemption timer counts when bit `timerRate` of
  /-- After INIT the upper halves of RAX to RDI hold any value. SDM 3A Table 12-1 omits them. -/
  /-- After INIT, CR8 reads as before, and a write of that value is lost, against APM 2 14.1.3. -/
  /-- After some progress the fault of a gather, scatter or tile move waits for the next attempt. -/
  /-- Alignment checking covers masked operands. APM 4 3.2.2. -/
  /-- Alignment checking covers MASKMOVQ and MASKMOVDQU. SDM 2 MASKMOVQ. -/
  /-- Alignment checking covers vectors. SDM 3A 7.15. -/
  /-- Alignment checking refuses FNSAVE and FRSTOR. SDM 3A 7.15. -/
  /-- Alignment checking wants a masked operand aligned to more than its lane. -/
  /-- Alignment checking wants a vector aligned to more than 16 bytes. -/
  /-- An absent or reserved nested entry does not report its mark for SSS. -/
  /-- An access across pages translates each of them a second time. -/
  /-- An access may pass the end of a 4 GB segment. SDM 3A 6.3. -/
  /-- An access neither manual calls atomic is made in pieces. SDM 3A 11.2.3.1. -/
  /-- An access past the last address raises #GP if its FS or GS base and offset are negative. -/
  /-- An access through a null SS raises #GP. APM 2 4.5.1. -/
  /-- An aligned move with no active lane checks alignment. SDM 2A 2.8.1, APM 4 MOVAPS. -/
  /-- An element of a gather or scatter is not atomic. SDM 3A 11.2.3.1, APM 1 3.9.1.3. -/
  /-- An element of a repeated string instruction is not atomic. APM 1 3.9.1.3. -/
  /-- An entry or exit that ends long mode loses the registers that only 64-bit code can name.
  /-- An event that VMRUN delivers does not run in the host's interrupt shadow. APM 2 15.21.5. -/
  /-- An EVEX gather that faults after progress clears its destination above the vector length. -/
  /-- An exit after a fault saves RF as that fault would push it. -/
  /-- An exit after MOV SS need not save the delayed single step. SDM 3C 30.3.4. -/
  /-- An exit for #DB leaves the branch controls of DEBUGCTL set. APM 2 15.12. -/
  /-- An exit for a shutdown may save any state. APM 2 15.14.3. -/
  /-- An exit for a task switch saves RF as delivery would push it. -/
  /-- An exit for INT1 saves RF as it was before the instruction. -/
  /-- An exit for INVPCID need not report its operands. -/
  /-- An exit from narrower code loses the upper halves of registers, and a VMX entry into such
  /-- An INIT sent to a guest that waits for its start exits afterwards. SDM 3C 28.2. -/
  /-- An injected exception 21 counts towards a double fault. SDM 3A Table 7-4. -/
  /-- An injected NMI blocks the next one without virtual NMIs. SDM 3C 29.6.1. -/
  /-- An INS or OUTS that stops part-way sets RF even under `suspendKeepsRf`. -/
  /-- An instruction that is too long fetches its sixteenth byte before it faults. -/
  /-- An instruction that is too long fetches more bytes before it faults. Intel erratum SPR60. -/
  /-- An instruction that names a register twice first faults for disabled state. -/
  /-- An instruction timeout does not report the event being delivered. SDM 3C 30.2.4. -/
  /-- An instruction timeout loses the state of the guest. SDM 3C 30.2.1. -/
  /-- An interrupt from virtual-8086 mode need not keep segment bases. SDM 2 INT n. -/
  /-- An interrupt that STI or a load of SS delays is taken before #MF. -/
  /-- An interrupted comparison of strings shows the flags it began with. SDM 2B REPE. -/
  /-- An MMX load resets the x87 stack top, and then faults on an operand it has found. -/
  /-- An MMX store that faults keeps the x87 stack top. SDM 3A 7.5. -/
  /-- An MSR instruction with an immediate ignores EVEX.W. APX 6.49. -/
  /-- An offset must be canonical before the FS or GS base is added. APM 2 1.1.3 against 4.5.3. -/
  /-- An operand that must be aligned reports a segment fault first. -/
  /-- An operand whose end is out of range faults before its start is checked. SDM 3A 7.9. -/
  /-- An SSE instruction of several steps sets its status flags, and then starts again. -/
  /-- An SSE instruction reads only the half of its operand that it uses. SDM 2 UNPCKLPS. -/
  /-- An SVM guest with a scaled counter reads anything from TSC_ADJUST. -/
  /-- An undefined clean bit covers the fields that have no bit. APM 2 15.15.3. -/
  /-- An undefined flag or result is any value, not the processor's function of the inputs. -/
  /-- An unlocked update that reads no flag sets its flags before its store faults. -/
  /-- An unselected lane of a masked access is translated. SDM 2 VMASKMOV, APM 2 5.4.2. -/
  /-- An unselected lane of a VEX masked move faults. APM 4 VMASKMOVPS. -/
  /-- An update of posted interrupts, a virtual APIC or leased memory does not wait for older
  /-- An x87 function gives any result outside its domain. -/
  /-- An x87 instruction on registers loses the data pointer. SDM 1 8.1.8, APM 2 11.5.10. -/
  /-- An x87 or FXSAVE area faults at its two ends first. -/
  /-- An x87 store that an exception stops still checks its address. -/
  /-- An XSAVE area or an aligned 512-bit store without a mask faults first if the upper half of
  /-- Any nested fault may be marked as a fetch if the host's tables cannot forbid code.
  /-- Any slow instruction or delivery times out, not only exceptions and restarts. SDM 3C 28.2. -/
  /-- Any tail of an operand past the end of the address range wraps or not, and lanes or halves get
  /-- ARPL refuses a read-only segment even if it writes nothing. SDM 2 and APM 3 ARPL. -/
  /-- Bad top entries of PAE paging are refused where they need not be. -/
  /-- BOUND, POPA and operands accessed in two steps check and access their parts in any order. -/
  /-- BSF and BSR change only ZF. SDM 2A BSF, note 2. -/
  /-- BSF and BSR of zero clear the upper half of their destination. SDM 2A BSF, note 1. -/
  /-- Cached translations outlast a change of CR4.PSE or EFER.NXE, and the setting of CR4.SMEP.
  /-- Cached translations outlast the setting of CR4.PKE or CR0.PG. SDM 3A 5.10.4.1 against
  /-- Changing CR0.WP or CR4.CET loads the top entries of PAE paging. APM 3 MOV CRn. -/
  /-- Changing the busy bit of a task checks, and may write, all eight bytes of its descriptor. -/
  /-- CLFLUSH does not order stores to other lines. APM 3 CLFLUSH. -/
  /-- CLRSSBSY checks alignment before the address of the first byte. -/
  /-- CLRSSBSY keeps the shadow stack if the token is invalid. APM 3 CLRSSBSY. -/
  /-- CLWB runs under VEX or EVEX. -/
  /-- CMOV skips its load when the condition is false. APM 3 CMOVcc. -/
  /-- CMPccXADD needs alignment. APX 4.2.9 against SDM 2A 2.6.2. -/
  /-- CMPS, other than REPE CMPSB, checks the operand at RDI first. -/
  /-- Code fetched early under `staleCode` is kept when its own processor changes it; running it
  /-- Code is copied early and run later, but not after newer code has run. SDM 3A 11.1.3, APM 2
  /-- Code that another agent changed runs out of order, or is stuck. SDM 3A 11.1.3. -/
  /-- Condition codes that an x87 instruction does not set are undefined. SDM 2 and APM 5 FADD. -/
  /-- CR0 need not keep its unused low bits. APM 2 3.1.1, APM 3 MOV CRn. -/
  /-- CR3 need not keep its unused low bits. SDM 3A 5.5.2, APM 2 3.1.2. -/
  /-- CR4.LA57 can change in long mode, which is not modelled. APM 2 3.1.3. -/
  /-- CVTPI2PD from memory uses the MMX unit. APM 5 CVTPI2PD. -/
  /-- CVTPI2PS from memory uses the MMX unit. SDM 2 and APM 5 CVTPI2PS. -/
  /-- Debug traps are inexact even for an unrepeated instruction on data, and unselected lanes match
  /-- Debug traps are inexact even for system instructions and delivery. -/
  /-- Debug traps do not follow and report exactly the accesses to watched bytes, and the trap on a
  /-- Delivering an interrupt does not discard prefetched code or wait for the stores of its frame.
  /-- Delivery and call gates check and store one slot at a time from the top, then the target. -/
  /-- Delivery checks the stack pointer as well as the slots of the frame. -/
  /-- Delivery need not pad a selector with zeros. -/
  /-- Delivery starts on the shadow stack before it pushes. APM 3 INT. -/
  /-- Delivery, gates and system instructions read and check their tables and operands in any order,
  /-- DR6 and DR7 keep or reset their bits for transactions and bus locks. -/
  /-- DR6 names any breakpoints, though no access came near watched bytes. -/
  /-- ENQCMD and ENQCMDS check their destination before they read the command. -/
  /-- ENTER on a 16-bit stack carries into the upper bits of the frame pointer. -/
  /-- ENTER, PUSHA and a far CALL check and store one slot after another. -/
  /-- Entering a guest does not wait for buffered stores. SDM 3A 11.3 and APM 2 7.6.4 do not list
  /-- Entering a guest, leaving one on Intel, or a switch of EPT by VMFUNC keeps prefetched code. -/
  /-- Entering a handler, except for a page fault, does not wait for buffered stores, as SDM 2A says
  /-- Entering the handler of a page fault does not wait for buffered stores, against
  /-- EPT lookups cached under another VPID miss the APIC-access page. SDM 3C 32.4.5. -/
  /-- Every data fault records the bytes that the guest could run. APM 2 15.8.4. -/
  /-- EVEX zeroing without a mask is ignored. AMD erratum 1339. -/
  /-- Exits from compatibility mode report only 32 bits of an address. SDM 3C 30.2.1. -/
  /-- F3 90 with REX.B, where vendors differ, raises #UD. SDM 2A 2.1.1, APM 3 1.2.6. -/
  /-- FCOMI clears C1. SDM 2 FCOMI, APM 5 FUCOMI. -/
  /-- FCOMI keeps OF, SF and AF. APM 1 6.5. -/
  /-- Fetch, clock reads and APIC writes pass MFENCE. SDM 2 MFENCE and RDTSC, 3A 13.12.3. -/
  /-- Fields that a VMX exit does not use hold anything, not zero or their old value. -/
  /-- FLD does not push a denormal whose exception is unmasked. APM 1 6.8.6.2. -/
  /-- FSCALE by zero and a remainder by infinity can underflow. SDM 2 FSCALE, FPREM, FPREM1. -/
  /-- FXRSTOR and XRSTOR check MXCSR first, or in field order. -/
  /-- FXSAVE and FXRSTOR first check a 4-byte access at the start of the area. -/
  /-- Gates and far returns use all 64 bits of a shadow stack pointer, against SDM 2A CALL. -/
  /-- Half-precision estimates flush denormal operands and results. APM 4 VRCPPH. -/
  /-- HLT halts although TF is set. -/
  /-- HRESET ignores its ModRM byte. SDM 2A HRESET. -/
  /-- In 64-bit mode a bad end of a small operand faults before its alignment. -/
  /-- In a 16-bit task INT n obeys a redirection map, ignores it or faults. SDM 3A 10.6. -/
  /-- In compatibility mode LAR and LSL need the second entry inside the table. -/
  /-- In long mode a far JMP need not refuse a shadow stack above 4 GB. APM 3 JMP. -/
  /-- In protected user code a selector on the stack uses its whole slot.
  /-- Independent accesses of one instruction happen in any order, apart from those under
  /-- INIT and startup signals pass older signals, and a startup signal may never arrive.
  /-- INIT keeps XCR0 or the breakpoint masks. APM 2 14.1.3. -/
  /-- INS and OUTS report no address for an unusable segment in 64-bit mode. SDM 3C 30.2.1. -/
  /-- Instructions on masks, non-temporal stores and stores of one lane ignore EVEX zeroing.
  /-- INT1 keeps the hits that an earlier debug exception left in DR6. -/
  /-- INT1 leaves a debug control as it was. -/
  /-- Invalid bytes are fetched up to any length that an instruction could have. APM 2 Table 8-9. -/
  /-- INVLPGA misses a guest with nested paging. Linux 7.2, `svm_flush_tlb_gva`. -/
  /-- INVLPGB does not wait for a processor under another ASID than the one named, or for a guest in
  /-- INVLPGB for one context does not wait for a processor in another. APM 3 TLBSYNC. -/
  /-- INVLPGB of a 32-bit or 16-bit address drops nothing if RAX sets any of bits 56 to 52,
  /-- IRET and a far RET read, check and release their frame in any order. -/
  /-- IRET inside virtual-8086 mode clears RF. -/
  /-- IRET that loads VIF keeps TF. The SDM is silent. -/
  /-- IRET to a task that is refused raises #GP. SDM 2 IRET. -/
  /-- IRET to virtual-8086 mode reads data selectors as words or as whole slots. -/
  /-- IRET to virtual-8086 mode refuses an offset above 16 bits. SDM 2A IRET. -/
  /-- LAR does not check the second entry of a descriptor. SDM 2 LAR. -/
  /-- LAR leaves bits 19:16 undefined. SDM 2 LAR. -/
  /-- Leaving narrower code for 64-bit code or a host clears the upper half of RSP. -/
  /-- Lists refuse MSRs 900H to FFFH like those of the APIC. SDM 3A 13.12.4. -/
  /-- LLDT and LTR read two entries throughout long mode. SDM 3A 3.5.2. -/
  /-- LMSW does not serialize. APM 2 7.6.4. -/
  /-- Loads of one string instruction pass each other. SDM 3A 11.2.3.1, APM 2 7.2. -/
  /-- LOCK is ignored on RMPUPDATE outside 64-bit mode. -/
  /-- Long mode refuses a 16-bit task, or one that was never loaded. -/
  /-- Marking a descriptor that crosses a cache line traps as a bus lock. SDM 3B 20.3.1.6. -/
  /-- Marking a segment as accessed checks, and may write, all eight bytes of its descriptor. -/
  /-- MASKMOVDQU checks its upper half first. -/
  /-- MASKMOVQ and MASKMOVDQU check their operand as 8-byte accesses. -/
  /-- MASKMOVQ and MASKMOVDQU check unselected bytes. SDM 2 MASKMOVQ. -/
  /-- MASKMOVQ needs CR4.OSFXSR. APM 5 MASKMOVQ. -/
  /-- Memory faults of MONITOR precede its intercept, and the intercepts of INVLPGB precede #UD.
  /-- MONITOR accepts an execute-only CS. The fault list of SDM 2 MONITOR against its text. -/
  /-- MONITOR and MWAIT run outside the kernel. APM 3 MONITOR. -/
  /-- MOV to CR3 loads the top PAE entries before older stores land, against SDM 3A 11.3. A VMX
  /-- MOV to CR8 does not serialize. SDM 3A 11.3. -/
  /-- MOVBE runs with both 66 and REX.W. SDM 2A 2.2.1.2. -/
  /-- MOVDIR64B checks the alignment of its destination before it loads. -/
  /-- MOVDIR64B needs an aligned offset. SDM 2 MOVDIR64B. -/
  /-- MWAIT and MWAITX ignore the upper half of RCX. APM 3 MWAIT, MWAITX. -/
  /-- MWAIT or MWAITX leaves RF set, loses its single step, and may put off a trap that is held. -/
  /-- MWAIT waits although TF is set. -/
  /-- Non-temporal stores pass, and are passed by, other stores. SDM 3A 11.2.2, APM 2 Table 7-4. -/
  /-- OF after SAR by more than one need not be clear. -/
  /-- Of two reordered accesses, the later one faults before the earlier one is done. SDM 3A 7.9. -/
  /-- One half of a 256-bit dot product faults before the other adds. AMD erratum 1288. -/
  /-- Only in long mode does a return refuse a shadow stack above 4 GB. APM 3 RET, IRET. -/
  /-- Outside 64-bit mode SMSW defines only 16 bits. SDM 2 SMSW. -/
  /-- Outside 64-bit mode the fifth bit of a vector number is ignored. AMD erratum 1339. -/
  /-- Outside 64-bit mode the unused half of an SSE operand must be in the segment. -/
  /-- Outside 64-bit mode VPEXTRD and VPINSRD run with W set. APM 4 VPEXTRD. -/
  /-- Outside 64-bit mode VZEROUPPER ignores the top bit of `vvvv`. -/
  /-- Outside guests, INIT goes before a single-step trap. SDM 3A 7.9, APM 2 8.5. -/
  /-- Outside long mode a breakpoint of length 8 matches as on either vendor. -/
  /-- Outside protected user code a selector on the stack uses its whole slot. -/
  /-- Overlapping lanes of a scatter are stored in any order. APM 4 1.3.3. -/
  /-- POP to memory from a 16-bit stack addresses its operand with a stack pointer that carries past
  /-- POPA does not read the saved stack pointer. SDM 2 POPA. -/
  /-- POPF that loads VIF keeps TF, against APM 3 POPF. -/
  /-- PPR reaches the virtual-APIC page before the exit, and RDMSR also gives the four bytes above
  /-- Precision control 1 is reserved, so any is used. SDM 1 8.1.5.2, APM 1 6.2.3.2. -/
  /-- PREFETCHW marks its page dirty. -/
  /-- PVALIDATE checks its page outside an encrypted guest too. APM 3 PVALIDATE. -/
  /-- RDPRU changes CF and clears the other flags. APM 3 RDPRU. -/
  /-- RDSSP runs in the 8086 modes. SDM 2B RDSSP. -/
  /-- REP MOVS and STOS check the next target as for a load, or the last element again. -/
  /-- REP MOVS raises #GP in place of #SS. -/
  /-- REP MOVS that overwrites its source through another mapping stores any value. -/
  /-- REP with 32-bit addresses clears the upper halves of pointers of LODS, CMPS and SCAS. -/
  /-- REP with 32-bit addresses clears upper halves for INS and OUTS. -/
  /-- REP with 32-bit addresses first clears upper halves: RCX, and pointers of MOVS and STOS. -/
  /-- REPE CMPSB checks the operand at RDI first. -/
  /-- Reserved values in AVIC, and debug traps at its exits, are stuck. -/
  /-- Restoring 32-bit x87 pointers in 64-bit mode clears the selectors. APM 2 11.5.10. -/
  /-- Restoring 64-bit x87 pointers keeps all their bits. APM 2 11.5.10. -/
  /-- RF stays clear when an instruction stops part-way, against APM 2 3.1.6. -/
  /-- RSM outside the kernel raises #GP, not #UD. -/
  /-- RSTORSSP checks alignment before the address of the first byte. -/
  /-- Running code that its own non-temporal stores wrote may be stuck until it serializes.
  /-- SAVEPREVSSP checks the mode bit. APM 3 SAVEPREVSSP. -/
  /-- Setting a flag in a page table or descriptor does not wait for older stores.
  /-- SKINIT runs if only the SVM lock is listed. The fault list of APM 3 SKINIT against its
  /-- Small parts of VMRUN and of its exits are free (docs/GUESTS.md). -/
  /-- Some EVEX instructions misread RSP. AMD erratum 1513. -/
  /-- Some faults save RF as 0, such as a double fault, a #GP or one in a switch of tasks. -/
  /-- Some stores of an instruction are made before it faults. SDM 3A 11.1.1. -/
  /-- Stack and system instructions and deliveries exit on the APIC-access page where a move would
  /-- Stepping on branches traps on entering a handler, or miscounts a system call or its return.
  /-- Stepping on branches, and recording them, counts those not taken. APM 2 13.1.6. -/
  /-- STI and MOV SS do not delay exits for interrupts, NMIs and INIT, and STI need not delay the
  /-- STI delays nothing if an NMI is pending. SDM 2 STI, APM 3 STI. -/
  /-- Stores of one string instruction pass each other. SDM 3A 11.2.4.1. -/
  /-- Switching paging is stuck unless the code keeps its address. SDM 3A 12.8.5, APM 2 14.6. -/
  /-- SYSCALL does not check its entry point. APM 3 SYSCALL. -/
  /-- SYSENTER from virtual-8086 mode copies the user's tracker if the kernel's tracking is off,
  /-- SYSENTER_CS keeps 16 bits. APM 2 6.1.2. -/
  /-- Task-state segments fault before the exit for a task switch. SDM 3C 28.4.2. -/
  /-- TDCALL is decoded in a virtual machine. -/
  /-- The address of a page fault has any value in place of AMD's tag. APM 2 5.10.3. -/
  /-- The address of the last byte is checked on its own. Intel erratum SRF41. -/
  /-- The alignment check of user code applies to its shadow stack. -/
  /-- The APIC departs from what AMD chips do with doubtful bits, commands about a level, a request
  /-- The APIC may show a refused message or a bad address at any time. APM 2 16.4.6. -/
  /-- The base of FS, GS or a system table must be canonical for a 32-bit address too.
  /-- The base of FS, GS or a system table must be canonical for a 64-bit address. -/
  /-- The controls for INVPCID and VPID act although their field is not active, which is stuck.
  /-- The count of PAUSE instructions may restart, or end one early. APM 2 15.9 and 15.14.4. -/
  /-- The deadline timer interrupts as it is armed, or expires early. Intel erratum SPR124. -/
  /-- The dirty flag is set in a step of its own, before the write. SDM 3A 5.8. -/
  /-- The EVEX broadcast bit on a register is ignored. AMD erratum 1339. -/
  /-- The fault for a guarded debug register saves RF as 0. -/
  /-- The fifth bit of a mask or tile number is ignored. APX 3.1.2.3.3. -/
  /-- The fourth bit of a mask number is ignored. AMD erratum 1332. -/
  /-- The FRED frame of an NMI omits the delay after STI. SDM 3A 8.3.2.1 against 8.3.5. -/
  /-- The interrupt shadow that VMRUN loads acts as after MOV SS. APM 2 15.21.5. -/
  /-- The kernel's read of the legacy map ignores the AC flag. SDM 1 18.3.6. -/
  /-- The local table is refused while its selector is null. APM 3 INT. -/
  /-- The lowest slot of a shadow frame is checked before the token is taken. -/
  /-- The operand of INS or OUTS faults before permission is checked. APM 2 8.5. -/
  /-- The pieces of a torn wide load use separate translations. SDM 3A 11.1.1, APM 2 5.5.3. -/
  /-- The pieces, lanes or rows of one operand, and the fields of FSAVE and FSTENV, are stored in
  /-- The pieces, lanes, rows or parts of one operand, the frames that ENTER, POPA, IRET and a far
  /-- The preemption timer may lose less than its conversion to ticks of the crystal clock drops. -/
  /-- The second cache line of an access is translated on its own. Neither manual says. -/
  /-- The second half of a descriptor at the last index is read from entry 0. -/
  /-- The segment of the first active lane is checked before alignment. -/
  /-- The step of `dirtyMarkedApart` marks an entry that no longer permits the write. SDM 3A 5.8. -/
  /-- The store of an unlocked read-modify-write is translated again. SDM 3A 5.10.2.2. -/
  /-- The target of REP MOVS faults before its source. -/
  /-- The token of a task must end an aligned block of 32 bytes. -/
  /-- The upper half of a 256-bit operand or a 512-bit load has its own address and checks. -/
  /-- The upper half of a 512-bit store has its own address and checks. AMD erratum 1469. -/
  /-- The upper halves may be lost while long mode is off. -/
  /-- The upper halves of registers may be lost in code that cannot name them. -/
  /-- The XSAVE family first checks a 4-byte access at the start of the area. -/
  /-- Translations are dropped for INVLPGB before the issuer's stores land. APM 3 INVLPGB. -/
  /-- Translations are dropped for INVLPGB while accesses still use them. APM 3 TLBSYNC. -/
  /-- Truncation of BF16 accepts an embedded mode. AVX10.2 12.1 lists none. -/
  /-- Turning long mode off loses the registers that only 64-bit code can name. SDM 1 3.4.1.1. -/
  /-- UD0 (SDM 2 UD) and UD1 (APM 3 UD0) may raise #UD before their operand is fetched. -/
  /-- Undefined bits in exits for a full log or a time-out are free, and either VMCS
  /-- Undefined bits in what a VMX exit reports are free. -/
  /-- Under `avxMayNeedSse`, AVX-512 forms need SSE enabled. APM 4 3.2.1. -/
  /-- Under `avxMayNeedSse`, VEX forms need SSE enabled. APM 4 VPERMD, VTESTPS. -/
  /-- Under `avxMayNeedSse`, VLDMXCSR and VSTMXCSR ignore CR0.EM. -/
  /-- VCOMX ignores the length bits. AVX10.2 8.1. -/
  /-- VCVT2PS2PHX reads its inactive lanes. AVX10.2 9.2. -/
  /-- VCVT2PS2PHX treats exceptions as masked. AVX10.2 9.2. -/
  /-- VCVTPS2PH checks its store before it records exceptions. SDM 3A 7.9. -/
  /-- Vector arithmetic loads its operand again after checking it. APM 2 7.4.3. -/
  /-- VERW runs with LOCK. -/
  /-- VEX.L set on a scalar instruction is unpredictable, here #UD. SDM 2 ADDSS. -/
  /-- VFIXUPIMM treats exceptions as masked. SDM 2C VFIXUPIMMPD. -/
  /-- VLDMXCSR and VSTMXCSR are invalid while XCR0 disables AVX. APM 4 LDMXCSR. -/
  /-- VMRUN and #VMEXIT check the top entries of PAE paging. APM 2 15.5.1 and 15.6. -/
  /-- VMRUN may use the fields of VMSAVE in the host save area. APM 2 15.5.1. -/
  /-- VPCMPESTRI and VPCMPESTRM ignore VEX.W. APM 4 VPCMPESTRI. -/
  /-- VPERMQ and VPERMPD run with W clear. -/
  /-- VREDUCE flushes only a masked underflow. SDM 1 10.2.3.3. -/
  /-- WBINVD with the prefix F2 exits as WBNOINVD. -/
  /-- Where the APM leaves AVIC open, it need not act as docs/GUESTS.md lists. -/
  /-- Which doubtful states VMRUN refuses, and small effects of entering, running and leaving a
  /-- With a count of zero, REP INS or OUTS does nothing. SDM 2 REP, APM 3 1.2.6. -/
  /-- With a held trap, stepping on branches counts one that is not taken. -/
  /-- With AMD's address tags on, every segment prefix counts in 64-bit code. APM 2 2.5.2. -/
  /-- With AVX, an aligned 16-byte access tears unless it is an aligned move. SDM 3A 11.1.1. -/
  /-- With CR0.NE clear, MMX raises #MF instead of waiting, and a single-step trap that a load of SS
  /-- With CR4.OSFXSR clear, FXSAVE and FXRSTOR move the SSE registers, or leave out MXCSR. SDM 2A
  /-- With denormals read as zero, VSCALEF misses one range of underflows. -/
  /-- With RDTSC exiting, RDMSR does not scale the counter and may not offset it. SDM 3C 27.6.5. -/
  /-- With transactions disabled, no single-step trap follows XBEGIN. SDM 1 17.3.7. -/
  /-- With transactions disabled, XBEGIN resets the branch tracker. SDM 1 18.3.7.1. -/
  /-- With virtual NMIs, IRET may or may not unblock physical ones. APM 2 15.21.10. -/
  /-- With x2AVIC, an incomplete logical IPI reports the target's number, not its place in the
  /-- Without AVX-512, bytes that start like EVEX are fetched to the length of BOUND. -/
  /-- WRMSR to a segment base does not serialize. APM 3 Appendix E. -/
  /-- Wrong controls for the size of addresses count as wrong host state. SDM 3C 29.2.4. -/
  /-- WRPKRU does not wait for older stores. SDM 2 WRPKRU. -/
  /-- WRSS checks alignment before the address of the first byte. -/
  /-- WRUSS checks alignment before the address of the first byte. -/
  /-- XRSTOR and XRSTORS fault for state that XFD disables before they check header and area. -/
  /-- XRSTOR checks the last 40 bytes of a standard header. APM 4 XRSTOR. -/
  /-- XSAVES and XRSTORS check their area in any order. -/
  /-- XTEST finds itself inside a lock that XACQUIRE elided. -/
  /-- ZF is undefined after a bit test. APM 3 BT. -/
  16 bits. SDM 3B 25.31.1. -/
  7.4.3. -/
  7.6.1. -/
  `loadsReorder` and `storesReorder`, and a scatter skips a lane that later lanes overwrite.
  `tearAligned16` has no effect, nor has `tearInLine` on loads. SDM 3A 11.1.1. -/
  accessed mark before it faults. -/
  against APM 3 INVLPGB. -/
  against SDM 1 Table 18-1. -/
  all but the instructions on masks and non-temporal stores. -/
  AMD errata 1218 and 1244. -/
  AMD erratum 1372. -/
  and a descriptor is used as it was when marked. -/
  another context. -/
  any order. -/
  APM 2 13.1.6. -/
  APM 2 15.9. -/
  APM 2 5.5.3. -/
  APM 2 8.4.2 and 15.25.6. -/
  APM 3 TLBSYNC. -/
  APM 4 MOVNTDQA. -/
  Appendix B. -/
  bits that a slot lacks, CR3, NT, VM, DR7.LE, the least limit and single steps. -/
  canonical. -/
  clears it where they keep it. -/
  cluster plus a quarter of the cluster's number, rounded down. -/
  code loses that of RSP. SDM 1 3.4.1.1 and 3C 29.3.2.3, APM 1 3.1.2.4. -/
  entries as serializing. -/
  evaluation. SDM 3C 32.2.3. -/
  exit for an NMI window. SDM 3C 28.4.1, and 3D Appendix C against 3C 28.2. -/
  exit that loads them does not wait for those stores. -/
  FXSAVE. -/
  guest, need not be the usual ones (docs/GUESTS.md). -/
  held back comes first. -/
  Intel errata HSD99 and BDM102. -/
  Intel erratum CML063. -/
  it. SDM 3C 32.1.3 and 32.5. -/
  its first 64 bytes wraps at 4 GB. -/
  load. -/
  may be stuck until it jumps or serializes. SDM 3A 11.1.3, 14.6. -/
  memory operand outside 64-bit mode. -/
  mode. -/
  multiples of 8. SDM 3A 11.2.3.1. -/
  not, or pass where they touch nothing. SDM 3C 32.4.4. -/
  notes the error of an access to a shadow VMCS. -/
  of INT n, against 3A 14.10. -/
  of its second load first. -/
  offset, a gate's second half or a task's stack pointer may be loaded after its turn, and the
  one address and matches breakpoints as a whole. -/
  or is stuck. APM 2 15.29.4.3. -/
  or not. -/
  pages of other contexts; the APM is silent. -/
  pseudocode. -/
  reserved words of a save area's header out of turn. See also `readingAhead`. -/
  RET read, and the operands of CMPS other than a repeated CMPSB are loaded in any order. A far
  SDM 1 10.4.6.2, 3A 14.3.1, APM 2 7.5.2. -/
  SDM 1 3.4.1.1; the APM is silent. -/
  SDM 1 8.1.10 and 10.5.1, APM 2 11.4. -/
  SDM 2 POP, PUSH, RET, IRET. -/
  SDM 3A 11.1.1. -/
  SDM 3A 11.1.2.1, APM 2 7.5.1. -/
  SDM 3A 11.2.3.1, 2 VPSCATTERDD. -/
  SDM 3A 11.3 does not list it. -/
  SDM 3A 13.5.4. -/
  SDM 3A 13.6.1 and 13.7. -/
  SDM 3A 14.10. -/
  SDM 3A 5.10.4.1 flushes only for the last, APM 2 5.5.3 only for the first. -/
  SDM 3C 29.2.1.2. -/
  SDM 3C 29.7.3. -/
  selector. SDM 2A IRET, APM 3 RET (Far). -/
  SKX84. -/
  so it does not wrap. -/
  stores. Marking a segment's descriptor this way also needs `markKeepsBuffer`. -/
  task slot is #TS or #GP. -/
  task switch saves RF as 1. -/
  the new value changes. SDM 3C 28.5.1. -/
  their own address or not. -/
  to itself while disabled, and the low half of PPR. -/
  VCVTPS2PH. -/
  VPMOVM2D, VPMOVM2Q, VPMOVD2M and VPMOVQ2M ignore the broadcast bit. AMD erratum 1339 has
  with other rights. -/
  | aasTestsByte
  | absentEntryUnmarked
  | accessesReorder
  | aliasedCopyUndefined
  | alignedWrapFaults
  | apicCornersFree
  | apicErrorsFree
  | apicExitsOptional
  | apicPageIgnoresAsid
  | apicPageMissed
  | apicWriteKeepsBuffer
  | apxMaskIgnored
  | areaAlignmentChecked
  | areaChecksFree
  | areaEndsChecked
  | areaFieldsJoined
  | areaStartChecked
  | arplNeedsWritable
  | avicFree
  | badCallChecksStack
  | badCallPushes
  | badStackInternal
  | bareTokenBlockChecked
  | baseChecked32
  | baseChecked64
  | basedLimitWraps
  | basedWrapFaults
  | bf16TruncationQuiet
  | bitTestByteAccess
  | bitTestFreesZero
  | boundsBaseUnchecked
  | breakpointAfterMovSs
  | broadcastIgnored
  | clflushOrdersNothing
  | clrssbsyAlignedFirst
  | clrssbsyKeepsStack
  | clwbUnderVex
  | clzeroFaultsInLine
  | clzeroPrefixIgnored
  | cmovSkipsLoad
  | cmpccxaddAligned
  | cmppsImmediate
  | cmpsChecksRdiFirst
  | commandBitsUnchecked
  | compressStoresLanes
  | comxLength
  | controlsKeepTlb
  | controlsNeedFlush
  | cr0DropsUnused
  | cr3DropsUnused
  | cr8WriteKeepsBuffer
  | cvtpi2pdEntersMmx
  | cvtpi2psEntersMmx
  | dataPointerCut
  | dataPointerLost
  | deadlineWriteInterrupts
  | debugAliasResolved
  | debugBitsFree
  | debugExitKeepsControls
  | debugSetsBusLockBit
  | debugTrapsInexact
  | deliveryKeepsBuffer
  | denormalLoadStops
  | descriptorCheckedWhole
  | digitsApart
  | directFarUntracked
  | dirtyMarkedApart
  | disabledPortBreakpoint
  | disabledSlotsReported
  | doubleFaultFrameFree
  | droppedSegmentKeepsBase
  | earlierVectorFirst
  | earlyWalkFault
  | emptyPortRepIdle
  | endBeforeAlignment
  | endbranchBeforeLength
  | endFaultsFirst
  | enqcmdTargetFirst
  | entryKeepsBuffer
  | entryTrimsTpr
  | errorCodeFree
  | errorSignalFree
  | estimateOnlyBounded
  | evexGatherCutsResult
  | evexMisreadsRsp
  | evexNeedsSse
  | evexReadAsBound
  | exitAddressNarrow
  | exitBeforeDeviceFault
  | exitControlsNarrow
  | exitDropsHeldStep
  | exitFetchesCode
  | exitKeepsBuffer
  | exitLosesUpperHalves
  | exitReadsDescriptors
  | exitSetsRf
  | exitsIgnoreInterruptShadow
  | failedCmpxchgWrites
  | failedEntryLoads
  | farCallPushesFirst
  | farShadowWhole
  | farTargetWhole
  | faultClearsRf
  | faultResetsFields
  | faultSkipsBuffer
  | faultTagFree
  | fcomiClearsC1
  | fcomiKeepsFlags
  | fetchBitNeedsNxe
  | firstLaneBeforeAlignment
  | fixupNeverFaults
  | flagsBeforeStore
  | floatOperandReloaded
  | frameFaultsReorder
  | framePaddingFree
  | framePushedInOrder
  | fredDropsStiDelay
  | free (f : ChipResult)
  | fxsaveWithoutSseFree
  | gateLoadsWideStack
  | gateRightsFree
  | gateTargetCheckedFirst
  | gatherClearsLowerMask
  | gatherClearsUnused
  | gatherCutsMask
  | gatherDefersFault
  | gatherElementTears
  | gatherTidiesMask
  | gatherTidiesUsedMask
  | gdFaultClearsRf
  | guestInterruptShadowHoldsTraps
  | guestRipWide
  | guestSwitchKeepsPrefetch
  | halfEstimateFlushes
  | halfFaultFlagsFree
  | halfReadChecksWhole
  | halfStoreFaultsFirst
  | headerTailChecked
  | heldEventNotIdle
  | heldStepTraps
  | heldTrapFree
  | highMaskIgnored
  | highPortMapRefused
  | highShadowOnJump
  | highShadowOnReturn
  | highVectorIgnored
  | hostShadowEnds
  | hresetOperand
  | identityUnderflows
  | idleExitFieldsFree
  | idleGatherCutsResult
  | idleMoveAligned
  | inactiveControlsAct
  | initBeforeStep
  | initKeepsControls
  | initKeepsCr8
  | initLowered
  | initUpperHalvesFree
  | injectedControlFaultCounts
  | injectedIntSteps
  | injectedNmiBlocks
  | instructionTimesOut
  | int1ExitKeepsRf
  | int1KeepsControls
  | int1KeepsHits
  | interceptOrder
  | interruptKeepsPrefetch
  | invalidLengthFree
  | invlpgaSparesNested
  | invlpgbKeepsCode
  | invlpgbPassesIssuer
  | invlpgbPassesTarget
  | invlpgbSeesHighBits
  | invlpgbSkipsBystander
  | invlpgbSkipsOtherAsid
  | invlpgbSplits
  | invpcidReportFree
  | ipiIndexCountsCluster
  | iretHostNmisFree
  | kernelBranchStepFree
  | kernelPrefixIgnored
  | kernelSelectorFillsSlot
  | keysKeepTlb
  | la57Changes
  | laneMoveWithW
  | larFreesLimit
  | largestLimitWraps
  | larLslSecondEntryInLimit
  | larSkipsSecondEntry
  | lastBranchFaults
  | lastByteChecked
  | lastCountFree
  | laterFaultFirst
  | laterLanesTried
  | leavingV86DropsBase
  | legacyAreaStartChecked
  | legacyFormRestarts
  | legacyMapIgnoresAc
  | legacyUpperHalvesLost
  | linesTranslatedApart
  | listsRefusePastApic
  | lldtLtrReadTwoEntries
  | lmswKeepsBuffer
  | loadPassesWalk
  | loadsReorder
  | lockedCr8WithRex
  | lockedRmpupdate
  | lockedVerw
  | lockElided
  | longBreakpointFree
  | longCodeBreakpoint
  | markKeepsBuffer
  | markLocksBus
  | markPassesStore
  | maskedAlignmentChecked
  | maskedFaultAnywhere
  | maskedLaneFault
  | maskedMadeWhole
  | maskedRangeFirst
  | maskedStoreProbesEnds
  | maskedStoreRestarts
  | maskedTriedWhole
  | maskedWholeAligned
  | maskmovAlignmentChecked
  | maskmovChecksAll
  | maskmovHalvesChecked
  | maskmovqFaultKeepsX87
  | maskmovqNeedsSse
  | maskmovUpperFirst
  | mfenceOrdersDataOnly
  | minmaxImmediate
  | misalignedBusLock
  | missingListedMsrFatal
  | mmxFaultKeepsTop
  | mmxResetsTopFirst
  | monitorWatchesCode
  | movbeTwoSizes
  | movdir64bAlignmentFirst
  | movdir64bOffsetAligned
  | movSsShadowAfterMovSs
  | movSsShadowAfterSti
  | msrImmediateW
  | mwaitIgnoresUpperRcx
  | mxcsrCheckFree
  | narrowPopCarries
  | narrowStackCarries
  | narrowTargetCanonical
  | narrowTaskMapFree
  | narrowTaskRefused
  | nestedFaultKeepsPage
  | nestedFetchMarked
  | nextBreakpointReported
  | nmiAfterSti
  | nonTemporalLoadsReorder
  | nonTemporalStoresReorder
  | notificationHidesRequest
  | nullLdtrRefused
  | nullSegmentSavedFree
  | nullSelectorKeepsBase
  | nullSsRaisesGp
  | oddAvic
  | oddVmcb
  | offsetCheckedBeforeBase
  | oldHitsKept
  | opmaskTidied
  | outerStackReadFirst
  | outerTargetCanonical
  | outsideDomainFree
  | overlongFetchesNext
  | overlongFetchesOn
  | pageFaultKeepsBuffer
  | pagesTranslatedTwice
  | pagingOffLosesRegisters
  | pagingSwitchNeedsIdentity
  | parkedInitKept
  | partialForwarding
  | partialQuotientFree
  | partialStoreOnFault
  | partOrderFree
  | patchUndefined
  | pauseCountLoose
  | pauseWithRexInvalid
  | pcmpstrFlagsBeforeFault
  | pcmpstrLengthNarrow
  | pdptesPassStores
  | pdptesRefused
  | pinsLoseMask
  | pkruPrefixIgnored
  | plainTrapsInexact
  | pointersWide
  | popaSkipsSlot
  | portOperandFirst
  | portSuspendSetsRf
  | postingKeepsBuffer
  | prefetchwMarks
  | pvalidateChecksPage
  | pviCoversV86
  | rangeImmediate
  | rdpruPrefixIgnored
  | rdpruSetsFlags
  | rdsspIn8086Mode
  | reduceKeepsDenormal
  | refusedProbeFaults
  | refusedVmrunKeepsCopy
  | refusedVmrunLoadsFree
  | refusedVmrunSaves
  | refusingEntryMarked
  | releasedLengthCut
  | repClearsUpper
  | repeatCheckedLast
  | repeatedLoads
  | repeatedStores
  | repeCmpsbChecksRdiFirst
  | repLoadClearsUpper
  | repMovsRaisesGp
  | repOutlivesCode
  | repPortClearsUpper
  | repProbesTarget
  | repTargetFaultsFirst
  | reservedPrecision
  | restoreClearsSelectors
  | restoreKeepsPointers
  | returnDisablesNull
  | returnDropsNull
  | returnLoadsWideStack
  | returnTargetCheckedFirst
  | rmwTranslatesTwice
  | roundImmediate
  | rsmChecksLevel
  | rstorsspAlignedFirst
  | sarFreesOverflow
  | savePaddingFree
  | saveprevsspChecksMode
  | scalarVexLength
  | scaledAdjustFree
  | scaleLosesUnderflow
  | scanKeepsFlags
  | scatterOverlapReorders
  | segmentBaseWriteKeepsBuffer
  | segmentBeforeAlignment
  | selectorFillsSlot
  | shadowAlignmentChecked
  | shadowFrameFirst
  | shadowFramePushedInOrder
  | shadowOrderFree
  | shadowPaddedAlways
  | shadowReturnCut
  | shadowSavesWholeIp
  | shadowSlotCheckedFirst
  | shiftByZeroSkipsStore
  | shutdownLosesGuest
  | sizesAreHostState
  | skinitWithSvmLock
  | smswFreesUpperHalf
  | spareCleanBitsCount
  | spuriousPageFault
  | stackTopChecked
  | staleCode
  | staleOwnCode
  | startupLost
  | startupUnordered
  | steppedHaltStops
  | steppedWaitStops
  | stepShowsOldFlags
  | stoppedCompareSilent
  | stoppedStoreChecked
  | storeEvexBitIgnored
  | storesReorder
  | storeTearsMidLine
  | streamedCodeMissed
  | stringElementTears
  | stringLoadsReorder
  | stringStoresReorder
  | supervisorAreaChecksFree
  | suppressIgnored
  | suspendKeepsRf
  | suspendShowsOldFlags
  | svmEffectsFree
  | svmReportsFree
  | switchLosesRegisters
  | syscallMsrHalfCounts
  | syscallUnchecked
  | sysenterCopiesTracker
  | sysenterCsNarrow
  | systemChecksReorder
  | systemPrefixIgnored
  | systemTrapsInexact
  | tableIndexWraps
  | taggedPrefixesCount
  | taggedSsRaisesGp
  | taskCheckedWhole
  | taskEffectsFree
  | taskExitSetsRf
  | taskFaultsBeforeExit
  | taskIretRaisesGp
  | taskSelectorFillsSlot
  | taskTokenBlockChecked
  | tdcallInGuest
  | tearAligned16
  | tearInLine
  | tearInsideLine
  | tearInsideWord
  | tearIntoBytes
  | tearUnpromised
  | tileRowField
  | tileRowHighRegister
  | tileStopsForInterrupt
  | timeoutLosesEvent
  | timeoutLosesGuest
  | timerFollowsCounter
  | timerLossFree
  | timerOfOneStalls
  | tokenBlockChecked
  | tornLoadTranslatesLate
  | tornMoveTranslatesLate
  | tprReadPassesCr8
  | trappedFetchLooksUser
  | trapReportFree
  | trapResumeFlagFree
  | tscMsrUnscaled
  | udSkipsOperand
  | unclearedVmcsLingers
  | unpackReadsHalf
  | unselectedLaneTranslated
  | unsetCodesFree
  | untakenBranchTraps
  | untakenBranchTrapsIfHeld
  | unusableHidesAddress
  | upperHalfApart
  | upperHalvesLost
  | upperRspDropped
  | upperRspFree
  | userMonitor
  | v86IretClearsRf
  | v86RefusalsReorder
  | v86SlotsFree
  | v86VectorReadFree
  | vcvt2ps2phxNeverFaults
  | vcvt2ps2phxReadsAll
  | vdppsHalvesApart
  | vectorAlignmentChecked
  | vexGatherCutsResult
  | vexMxcsrIgnoresEm
  | vexMxcsrNeedsAvx
  | vexNeedsSse
  | vgetmantImmediate
  | vifIretKeepsTf
  | vifPopfKeepsTf
  | vipFaults
  | virtualPprInPage
  | virtualTprNarrow
  | vmeCoversProtectedMode
  | vmovddupReadsLess
  | vmrunChecksPdptes
  | vmxOptionsReportFree
  | vmxReportsFree
  | vpcmpImmediate
  | vpermqWithoutW
  | vzeroupperField
  | waitPrefixIgnored
  | waitSkipsDebug
  | walkSkipsBuffer
  | wbinvdHeedsRepne
  | wholeSaveArea
  | wideAlignmentChecked
  | wideStoreHalvesApart
  | wideStoresRepeat
  | wideV86Code
  | wideV86TargetRefused
  | wordShiftReadsAll
  | wordsPushedInOrder
  | wrapFree
  | writeProtectLoadsPdptes
  | writeProtectNeedsFlush
  | wrpkruKeepsBuffer
  | wrssAlignedFirst
  | wrussAlignedFirst
  | x87AreaAlignmentChecked
  | x87ErrorEndsDelay
  | xbeginResetsTracker
  | xbeginSkipsStep
  | xcrPrefixIgnored
  | xfdCheckedFirst
  | zeroingIgnored
  | zeroScanClearsUpperHalf
-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-! Behaviours that some processors show and others need not. `Chip/Standing` says which do. A case
@[expose] public section
docs/CLAIM.md. -/
end X86
inductive Choice
module
namespace X86
public import X86.Config.ChipResult
that the code leaves open without asking a choice is open in every profile. See docs/MEMORY.md and
