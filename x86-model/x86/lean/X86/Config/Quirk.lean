








  -- ## AMD
  -- ## AMD, where the manuals are open
  -- ## Intel
  -- ## Intel, where the manuals are open
  /-- 32-bit paging may use the upper half of CR3, against SDM 3A 5.3, as in erratum HSD64. -/
  /-- 64-bit code faults on clearing CR0.PG. SDM 3A 5.1.2. -/
  /-- A 16-bit underflow that faults also raises what it would if masked, in VCVTPS2PH only for a
  /-- A call gate ignores the AC flag when it pushes parameters. See `gateRightsFree`. -/
  /-- A call gate reads parameters with the rights of the level it enters, as if AC were set. Under
  /-- A debug fault also names the hits that a load of SS held. -/
  /-- A far pointer in memory has no 64-bit offset. APM 3 CALL (Far), LFS. -/
  /-- A far RET or IRET checks its target before the stack segment. -/
  /-- A far RET or IRET reads the descriptor before it refuses the level. -/
  /-- A far RET or IRET to a 16-bit stack clears the upper half of RSP. -/
  /-- A far transfer out of 64-bit mode drops the upper half of its target. SDM 2 CALL. -/
  /-- A handler refused to virtual-8086 code has its stack loaded first. -/
  /-- A handler refused to virtual-8086 code is not marked accessed. -/
  /-- A lane with its own address wraps in 64-bit mode and with 16-bit addresses too. See
  /-- A logarithm with a factor other than one is less accurate. SDM 1 8.3.10. -/
  /-- A masked vector operand wider than 64 bits may be checked for alignment. APM 4 3.2.2. -/
  /-- A near CALL pushes to the shadow stack first. -/
  /-- A null selector for SS may request any privilege level. APM 3 MOV, IRET. -/
  /-- A partial remainder leaves an exponent gap that is a multiple of 32. APM 5 FPREM. -/
  /-- A pop, or 32-bit push, of a selector may use only 16 bits of its slot. SDM 3B 25.31.1. -/
  /-- A refused POPF reads the stack first. -/
  /-- A register may turn split locks into faults. SDM 3A 11.1.2.3. -/
  /-- A restore keeps all 64 bits of the x87 data pointer. SDM 1 8.1.8. -/
  /-- A task slot at a refused address raises #GP that names nothing. See `errorCodeFree`. -/
  /-- A ten-byte x87 store checks both parts first. See `partOrderFree`. -/
  /-- A trap that a load of SS held back may also wait out the delay after STI. -/
  /-- A VEX masked load that is tried whole matches breakpoints on unselected lanes. -/
  /-- After INT and the fast calls and returns, the trap for held hits does not name them. -/
  /-- An interrupt delayed by STI or a load of SS may be taken before a load of SS that follows. -/
  /-- An MMX store resets the x87 stack top even if it faults. -/
  /-- Bit 11 of DR6 stays set while bus locks do not trap. -/
  /-- BOUND compares the lower bound before the upper one can fault. -/
  /-- BSF and BSR define only ZF. APM 3 BSF. -/
  /-- CF is undefined after SHL or SHR by the width of the operand or more. SDM 2 SAL. -/
  /-- CPUID reports SYSCALL only in 64-bit mode. SDM 1 21.1.5. -/
  /-- DR6 and DR7 keep their bits for transactions that CPUID does not list. -/
  /-- Each 8 bytes of MASKMOVQ and MASKMOVDQU have their own address. -/
  /-- Each lane under an opmask has its own address. -/
  /-- EFER may have LMSLE, and a write must keep LMA. APM 2 3.1.7. -/
  /-- Entering 64-bit code from 16-bit code or a 16-bit stack clears the upper half of RSP. See
  /-- Entering long mode faults if a 16-bit task is loaded. SDM 3A 12.8.5; APM 2 14.6.2 has no
  /-- Far transfers cancel MONITOR. APM 3 MWAIT. -/
  /-- FRED is modelled. APM 2 Appendix A only names its registers, so using it on AMD is stuck. -/
  /-- FSCALE by zero and FPREM by infinity never underflow. -/
  /-- FXSAVE and XSAVE save zero for the x87 pointers and opcode if no exception is pending. APM 2
  /-- In compatibility mode MOV to CR3 keeps translations if bit 63 of its register is set. -/
  /-- INIT leaves AMD's state, in which CS may hold code and TR a 16-bit task. APM 2 14.1.3. -/
  /-- INT n obeys the redirection map that it finds in a 16-bit task. -/
  /-- IRET reads the saved stack before it checks the code segment. -/
  /-- IRET to virtual-8086 mode reads the whole slots of ES, DS, FS and GS. -/
  /-- IRET unblocks non-maskable interrupts even if it faults. SDM 3A 7.7.2. -/
  /-- Loading a null selector may keep or clear the base, and an interrupt from virtual-8086 mode
  /-- LTR reads both entries before it checks the first. -/
  /-- MASKMOVQ and MASKMOVDQU match breakpoints on unselected bytes. -/
  /-- MONITOR checks all of RCX in 64-bit mode. SDM 2 MONITOR. -/
  /-- No single-step trap follows an instruction that switches tasks. SDM 3B 20.4.3. -/
  /-- Of two NaN terms of a dot product the lower lane's is kept. APM 4 DPPS. -/
  /-- Outside 64-bit mode some CET checks are not Intel's. APM 3 IRET, AMD erratum 1373. -/
  /-- Outside long mode a breakpoint of length 8 ignores only address bit 1. -/
  /-- PREFETCHW may mark the page dirty. APM 3 PREFETCHW. -/
  /-- RDRAND returns any value when it fails. APM 3 RDRAND. -/
  /-- SHA instructions accept a misaligned operand. APM 4 SHA1RNDS4. -/
  /-- Some MSR bits that AMD uses or drops are reserved. SDM 3A 2.2.1 and 6.8.8, APM 2 6.1.1. -/
  /-- Some opcodes decode differently. APM 3 Appendix A. -/
  /-- Stepping on branches may also trap on entering a handler. APM 2 13.1.6.2. -/
  /-- SYSCALL and SYSRET fault on a bad target before changing level. SDM 3A 4.5.2. -/
  /-- SYSENTER and SYSEXIT are invalid in long mode; their registers hold 32 bits. APM 2 6.1.2. -/
  /-- SYSRET changes only the selector of SS. APM 3 SYSRET. -/
  /-- Task switches can corrupt TR and the shadow stack. AMD errata 1226 and 1227. -/
  /-- The fault for a bad dedicated stack at the same level names SS. See `errorCodeFree`. -/
  /-- The fault for a guarded debug register names breakpoints on its instruction. -/
  /-- The fault for a table entry that only ends at a refused address names nothing. See
  /-- The flags are undefined after a MOV that names CRn or DRn. SDM 2 MOV CR, MOV DR. -/
  /-- The global bit is reserved in the two top page-table levels. APM 2 5.3.3. -/
  /-- The guard of a valid debug register is checked before privilege. See `systemChecksReorder`. -/
  /-- The interrupt controller has AMD's registers, fields and errors. APM 2 16.3 to 16.6. -/
  /-- The MSRs are AMD's (APM 2 Appendix A), not Intel's. -/
  /-- The stack selector in a task faults before the pointer. -/
  /-- The top entries of PAE paging may go unchecked until they are used. APM 2 5.5.3. -/
  /-- The XSAVE family checks the start of its area before the end. See `areaChecksFree`, for XSAVES
  /-- Unused bits of CR0 and CR3 may fault or be kept. APM 2 3.1 against APM 3 MOV CRn. -/
  /-- VCVTPH2PS and VCVTPS2PH do not check alignment. SDM 2A 2.5.9, 2.8.10. -/
  /-- VERW on memory may run in the 8086 modes. APM 3 VERW says it is invalid. -/
  /-- VEX and EVEX encodings may be invalid while SSE is disabled. APM 4 VPERMD and 3.2.1. -/
  /-- VEX instructions clear bits 256 to 511 even while XCR0 disables them. APM 4 1.2.2. -/
  /-- VLDMXCSR and VSTMXCSR may run while XCR0 disables AVX, against APM 4 LDMXCSR. -/
  /-- VREDUCE obeys flush-to-zero even if underflow is unmasked. -/
  /-- With CET a write need not mark a read-only entry dirty. SDM 3A 5.8. -/
  /-- With CR4.VME a refused IRET reads its frame first. -/
  /-- x87 records an opcode only when it raises an unmasked exception. SDM 1 8.1.9. -/
  /-- XRSTOR checks MXCSR first in the compacted layout too. See `mxcsrCheckFree`, for XRSTORS
  /-- XRSTOR reads all of a standard header. See `areaChecksFree`, for XRSTORS
  /-- XSAVES stores MXCSR even if it skips the SSE registers as unmodified. -/
  11.5.10. -/
  `errorCodeFree`. -/
  `gateRightsFree` it may leave AC, or the level too, as it was. -/
  `supervisorAreaChecksFree`. -/
  `supervisorAreaChecksFree`. -/
  `upperRspFree`. -/
  `wrapFree`. -/
  and XRSTORS `supervisorAreaChecksFree` and for FXRSTOR `accessesReorder`. -/
  denormal operand. See `halfFaultFlagsFree`. -/
  loads null selectors. APM 2 4.5.1 and 4.5.3, APM 3 INT. -/
  such check. -/
  | .amdInit | .gateCopiesAsCallee | .unusedControlBitsLoose | .extendedEfer | .amdApic
  | .compactedMxcsrFirst | .taskSelectorFirst | .taskSlotUnnamed | .iretReadsStackFirst
  | .controlMoveClobbersFlags | .pagingModeLocked | .longModeChecksTask | .taskSwitchEndsStep
  | .disabledHalfCleared | .mxcsrSavedApart | .verwWithoutProtection | .farTransferEndsMonitor
  | .faultNamesHeldHits | .gdFaultNamesCode => some .debugTrapsInexact
  | .faultNamesHeldHits | .gdFaultNamesCode | .gdBeforePrivilege | .rtmBitsKept
  | .fixedPartialRemainder | .stiHoldsTrap | .interruptIsBranch | .narrowCetDiffers
  | .gateCopiesIgnoreAc | .refusedReturnReadsCode | .narrowReturnClearsRsp | .narrowEntryClearsRsp
  | .heldHitsUnnamed => some .heldTrapFree
  | .identityNeverUnderflows | .scaledLogarithmLoose | .dataPointerKeptWhole | .readOnlyStaysClean
  | .longBreakpointSplit => some .longBreakpointFree
  | .longBreakpointSplit | .busLockBitStays | .maskedLoadWatchedWhole | .lanesWrap
  | .lowerBoundFirst => some .partOrderFree
  | .lowerBoundFirst | .ltrReadsBothFirst | .straddlingEntryUnnamed | .istFaultNamesSs
  | .ltrReadsBothFirst | .taskSelectorFirst => some .systemChecksReorder
  | .maskmovInHalves | .opmaskLanesApart => some .wrapFree
  | .maskmovWatchedWhole | .maskedLoadWatchedWhole => some .plainTrapsInexact
  | .maskmovWatchedWhole | .maskmovInHalves | .opmaskLanesApart | .halfUnderflowAsMasked
  | .monitorChecksRcx | .reduceAlwaysFlushes | .longShiftFreesCarry | .opcodeOnException
  | .msrBitsReserved | .faultingIretUnblocksNmi | .syscallChecksTarget | .halfConversionUnchecked
  | .narrowReturnClearsRsp => some .upperRspFree
  | .narrowTaskRedirects => .intel
  | .narrowTaskRedirects => some .narrowTaskMapFree
  | .nullStackIgnoresRpl | .sysretKeepsStackSegment | .farOffsetAtMost32 | .stackLoadEndsDelay
  | .refusedHandlerUnmarked => some .v86RefusalsReorder
  | .refusedPopfReads | .refusedHandlerTriesStack | .refusedIretReads
  | .refusedPopfReads | .v86SegmentsWide | .refusedHandlerTriesStack
  | .refusedReturnReadsCode | .iretReadsStackFirst
  | .rtmBitsKept | .busLockBitStays => some .debugBitsFree
  | .selectorSlotNarrow | .farTargetTruncated | .syscallBitNeeds64 | .mmxStoreResetsTopFirst
  | .shadowPushedFirst => some .shadowOrderFree
  | .splitLockControl | .fredDocumented | .shortPagingWideRoot | .heldHitsUnnamed
  | .sysenterLegacyOnly | .nullSelectorBaseLoose | .failedRdrandUndefined | .prefetchSetsDirty
  | .targetBeforeStackSegment => some .frameFaultsReorder
  | .targetBeforeStackSegment | .refusedIretReads | .refusedHandlerUnmarked => .amd
  | .taskSwitchBreaksShadow | .pdptesOnDemand | .narrowCr3MoveKeeps | .amdRegisters | .amdEncodings
  | .tenBytesCheckedFirst | .shadowPushedFirst | .areaProbedUpwards | .headerReadWhole
  | .topLevelGlobalReserved | .maskedOperandAlignment | .avxMayNeedSse | .mxcsrIgnoresXcr0
  | .v86SegmentsWide => some .v86SlotsFree
  | .x87PointersNeedException | .dotProductLowestNan | .scanFreesFlags | .shaAcceptsMisaligned
  | _ => none
  | amdApic
  | amdEncodings
  | amdInit
  | amdRegisters
  | areaProbedUpwards
  | avxMayNeedSse
  | busLockBitStays
  | compactedMxcsrFirst
  | controlMoveClobbersFlags
  | dataPointerKeptWhole
  | disabledHalfCleared
  | dotProductLowestNan
  | extendedEfer
  | failedRdrandUndefined
  | farOffsetAtMost32
  | farTargetTruncated
  | farTransferEndsMonitor
  | faultingIretUnblocksNmi
  | faultNamesHeldHits
  | fixedPartialRemainder
  | fredDocumented
  | gateCopiesAsCallee
  | gateCopiesIgnoreAc
  | gdBeforePrivilege
  | gdFaultNamesCode
  | halfConversionUnchecked
  | halfUnderflowAsMasked
  | headerReadWhole
  | heldHitsUnnamed
  | identityNeverUnderflows
  | interruptIsBranch
  | iretReadsStackFirst
  | istFaultNamesSs
  | lanesWrap
  | longBreakpointSplit
  | longModeChecksTask
  | longShiftFreesCarry
  | lowerBoundFirst
  | ltrReadsBothFirst
  | maskedLoadWatchedWhole
  | maskedOperandAlignment
  | maskmovInHalves
  | maskmovWatchedWhole
  | mmxStoreResetsTopFirst
  | monitorChecksRcx
  | msrBitsReserved
  | mxcsrIgnoresXcr0
  | mxcsrSavedApart
  | narrowCetDiffers
  | narrowCr3MoveKeeps
  | narrowEntryClearsRsp
  | narrowReturnClearsRsp
  | narrowTaskRedirects
  | nullSelectorBaseLoose
  | nullStackIgnoresRpl
  | opcodeOnException
  | opmaskLanesApart
  | pagingModeLocked
  | pdptesOnDemand
  | prefetchSetsDirty
  | readOnlyStaysClean
  | reduceAlwaysFlushes
  | refusedHandlerTriesStack
  | refusedHandlerUnmarked
  | refusedIretReads
  | refusedPopfReads
  | refusedReturnReadsCode
  | rtmBitsKept
  | scaledLogarithmLoose
  | scanFreesFlags
  | selectorSlotNarrow
  | shaAcceptsMisaligned
  | shadowPushedFirst
  | shortPagingWideRoot
  | splitLockControl
  | stackLoadEndsDelay
  | stiHoldsTrap
  | straddlingEntryUnnamed
  | syscallBitNeeds64
  | syscallChecksTarget
  | sysenterLegacyOnly
  | sysretKeepsStackSegment
  | targetBeforeStackSegment
  | taskSelectorFirst
  | taskSlotUnnamed
  | taskSwitchBreaksShadow
  | taskSwitchEndsStep
  | tenBytesCheckedFirst
  | topLevelGlobalReserved
  | unusedControlBitsLoose
  | v86SegmentsWide
  | verwWithoutProtection
  | x87PointersNeedException
-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-! Rules for one vendor's processors, chosen by `CpuModel.vendor`. Some fix a result and some leave
/-- AMD processors without CLWB may run FMA4 although CPUID hides it. -/
/-- By the vendor alone. `Sem.quirk` also heeds `liftedBy`. -/
/-- The choice under which chips of either vendor act either way. The other quirks where the
@[expose] public section
abbrev Quirk.liftedBy : Quirk → Option Choice
def CpuModel.hasQuirk (c : CpuModel) (q : Quirk) : Bool := c.vendor == q.vendor
def CpuModel.hidesFma4 (c : CpuModel) : Bool := c.hasQuirk .amdEncodings && !c.has .clwb
def Quirk.vendor : Quirk → Vendor
end X86
inductive Quirk
it open. A `Choice` in the profile can add a result: the manual's where it disagrees, or the other
manuals are open name their choice above. -/
module
namespace X86
public import X86.Config.Config
vendor's where the manuals are open. -/
