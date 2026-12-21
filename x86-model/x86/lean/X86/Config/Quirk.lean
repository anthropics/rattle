-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
module

public import X86.Config.Config

/-! Rules for one vendor's processors, chosen by `CpuModel.vendor`. Some fix a result and some leave
it open. A `Choice` in the profile can add a result: the manual's where it disagrees, or the other
vendor's where the manuals are open. -/

@[expose] public section
namespace X86

inductive Quirk
  -- ## Intel
  /-- The flags are undefined after a MOV that names CRn or DRn. SDM 2 MOV CR, MOV DR. -/
  | controlMoveClobbersFlags
  /-- 64-bit code faults on clearing CR0.PG. SDM 3A 5.1.2. -/
  | pagingModeLocked
  /-- Entering long mode faults if a 16-bit task is loaded. SDM 3A 12.8.5; APM 2 14.6.2 has no
  such check. -/
  | longModeChecksTask
  /-- No single-step trap follows an instruction that switches tasks. SDM 3B 20.4.3. -/
  | taskSwitchEndsStep
  /-- Some MSR bits that AMD uses or drops are reserved. SDM 3A 2.2.1 and 6.8.8, APM 2 6.1.1. -/
  | msrBitsReserved
  /-- IRET unblocks non-maskable interrupts even if it faults. SDM 3A 7.7.2. -/
  | faultingIretUnblocksNmi
  /-- SYSCALL and SYSRET fault on a bad target before changing level. SDM 3A 4.5.2. -/
  | syscallChecksTarget
  /-- VCVTPH2PS and VCVTPS2PH do not check alignment. SDM 2A 2.5.9, 2.8.10. -/
  | halfConversionUnchecked
  /-- A pop, or 32-bit push, of a selector may use only 16 bits of its slot. SDM 3B 25.31.1. -/
  | selectorSlotNarrow
  /-- A far transfer out of 64-bit mode drops the upper half of its target. SDM 2 CALL. -/
  | farTargetTruncated
  /-- CPUID reports SYSCALL only in 64-bit mode. SDM 1 21.1.5. -/
  | syscallBitNeeds64
  /-- An MMX store resets the x87 stack top even if it faults. -/
  | mmxStoreResetsTopFirst
  /-- MONITOR checks all of RCX in 64-bit mode. SDM 2 MONITOR. -/
  | monitorChecksRcx
  /-- VREDUCE obeys flush-to-zero even if underflow is unmasked. -/
  | reduceAlwaysFlushes
  /-- CF is undefined after SHL or SHR by the width of the operand or more. SDM 2 SAL. -/
  | longShiftFreesCarry
  /-- x87 records an opcode only when it raises an unmasked exception. SDM 1 8.1.9. -/
  | opcodeOnException
  /-- FSCALE by zero and FPREM by infinity never underflow. -/
  | identityNeverUnderflows
  /-- A logarithm with a factor other than one is less accurate. SDM 1 8.3.10. -/
  | scaledLogarithmLoose
  /-- A restore keeps all 64 bits of the x87 data pointer. SDM 1 8.1.8. -/
  | dataPointerKeptWhole
  /-- With CET a write need not mark a read-only entry dirty. SDM 3A 5.8. -/
  | readOnlyStaysClean
  /-- A register may turn split locks into faults. SDM 3A 11.1.2.3. -/
  | splitLockControl
  /-- FRED is modelled. APM 2 Appendix A only names its registers, so using it on AMD is stuck. -/
  | fredDocumented
  /-- 32-bit paging may use the upper half of CR3, against SDM 3A 5.3, as in erratum HSD64. -/
  | shortPagingWideRoot
  -- ## Intel, where the manuals are open
  /-- After INT and the fast calls and returns, the trap for held hits does not name them. -/
  | heldHitsUnnamed
  /-- A debug fault also names the hits that a load of SS held. -/
  | faultNamesHeldHits
  /-- The fault for a guarded debug register names breakpoints on its instruction. -/
  | gdFaultNamesCode
  /-- The guard of a valid debug register is checked before privilege. See `systemChecksReorder`. -/
  | gdBeforePrivilege
  /-- DR6 and DR7 keep their bits for transactions that CPUID does not list. -/
  | rtmBitsKept
  /-- MASKMOVQ and MASKMOVDQU match breakpoints on unselected bytes. -/
  | maskmovWatchedWhole
  /-- Each 8 bytes of MASKMOVQ and MASKMOVDQU have their own address. -/
  | maskmovInHalves
  /-- Each lane under an opmask has its own address. -/
  | opmaskLanesApart
  /-- A 16-bit underflow that faults also raises what it would if masked, in VCVTPS2PH only for a
  denormal operand. See `halfFaultFlagsFree`. -/
  | halfUnderflowAsMasked
  /-- BOUND compares the lower bound before the upper one can fault. -/
  | lowerBoundFirst
  /-- LTR reads both entries before it checks the first. -/
  | ltrReadsBothFirst
  /-- The fault for a table entry that only ends at a refused address names nothing. See
  `errorCodeFree`. -/
  | straddlingEntryUnnamed
  /-- The fault for a bad dedicated stack at the same level names SS. See `errorCodeFree`. -/
  | istFaultNamesSs
  /-- A call gate ignores the AC flag when it pushes parameters. See `gateRightsFree`. -/
  | gateCopiesIgnoreAc
  /-- A far RET or IRET reads the descriptor before it refuses the level. -/
  | refusedReturnReadsCode
  /-- A far RET or IRET to a 16-bit stack clears the upper half of RSP. -/
  | narrowReturnClearsRsp
  /-- Entering 64-bit code from 16-bit code or a 16-bit stack clears the upper half of RSP. See
  `upperRspFree`. -/
  | narrowEntryClearsRsp
  /-- A refused POPF reads the stack first. -/
  | refusedPopfReads
  /-- IRET to virtual-8086 mode reads the whole slots of ES, DS, FS and GS. -/
  | v86SegmentsWide
  /-- A handler refused to virtual-8086 code has its stack loaded first. -/
  | refusedHandlerTriesStack
  /-- INT n obeys the redirection map that it finds in a 16-bit task. -/
  | narrowTaskRedirects
  -- ## AMD
  /-- INIT leaves AMD's state, in which CS may hold code and TR a 16-bit task. APM 2 14.1.3. -/
  | amdInit
  /-- A call gate reads parameters with the rights of the level it enters, as if AC were set. Under
  `gateRightsFree` it may leave AC, or the level too, as it was. -/
  | gateCopiesAsCallee
  /-- Unused bits of CR0 and CR3 may fault or be kept. APM 2 3.1 against APM 3 MOV CRn. -/
  | unusedControlBitsLoose
  /-- EFER may have LMSLE, and a write must keep LMA. APM 2 3.1.7. -/
  | extendedEfer
  /-- The interrupt controller has AMD's registers, fields and errors. APM 2 16.3 to 16.6. -/
  | amdApic
  /-- A null selector for SS may request any privilege level. APM 3 MOV, IRET. -/
  | nullStackIgnoresRpl
  /-- SYSRET changes only the selector of SS. APM 3 SYSRET. -/
  | sysretKeepsStackSegment
  /-- A far pointer in memory has no 64-bit offset. APM 3 CALL (Far), LFS. -/
  | farOffsetAtMost32
  /-- An interrupt delayed by STI or a load of SS may be taken before a load of SS that follows. -/
  | stackLoadEndsDelay
  /-- SYSENTER and SYSEXIT are invalid in long mode; their registers hold 32 bits. APM 2 6.1.2. -/
  | sysenterLegacyOnly
  /-- Loading a null selector may keep or clear the base, and an interrupt from virtual-8086 mode
  loads null selectors. APM 2 4.5.1 and 4.5.3, APM 3 INT. -/
  | nullSelectorBaseLoose
  /-- RDRAND returns any value when it fails. APM 3 RDRAND. -/
  | failedRdrandUndefined
