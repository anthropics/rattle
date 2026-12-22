



















      gpIf (!options.monitorless && !(← cpu).has .monitor)
      let options ← waitOptions [(0, .maskedWake), (2, .monitorlessWait)]
      let shadow ← anyOf InterruptShadow.movSs [.none]
      maySkipDebug
      modifyRegs fun r => { r with interruptShadow := shadow }
      untimedWait options
    armMonitor seg addressSize
    checkLass seg la 1 .read
    gpIf ((← readGpr .b32 .rcx) != 0#32)
    gpIf ((← upperRcxSet) && (← quirk .monitorChecksRcx))
    let la ← linearAddress seg offset 1 .execute
    let loc ← monitorOperand seg addressSize .rax
    let options ← waitOptions [(0, .maskedWake), (1, .monitorx)]
    locatePages la 1 .read
    maySkipDebug
    orderLoads
    orderLoads
    persist fun r => { r with monitored := [] }
    requireMonitor
    requireMonitor
    setMonitored (loc.flatMap (← cpu).monitorLine)
    setMonitored []
    setMonitored []
    udIf (!(← shows .userMonitor))
    udIf (← MsrSwitch.kernelOnlyMonitor.applies)
    userMonitorOperand seg addressSize address
    when (!(← skippedByHost)) do
    when (!options.timed || (← readGpr .b32 .rbx) == 0#32) (untimedWait options)
    when (← skipsDebug) do
  else do
  else locate seg offset 1 .read
  gpIf (!Bits.subsetOf (Bits.zext 64 options) ((← cpu).bitsFor known))
  gpIf ((← readGpr .b32 control) >>> 1 != 0#32)
  if ← showsIf .monitorWatchesCode (seg == .cs && !r.in64BitMode && !r.cs.readable) then do
  if ← skippedByHost then do
  let offset := Bits.zext 64 (← readGpr addressSize.size address)
  let options ← readGpr .b32 .rcx
  let r ← regs
  let r ← regs
  let size := max 1 ((c.cpuid 5 0).eax.field 0 16)
  let waits := (!r.monitored.isEmpty || options.monitorless) && r.interruptShadow != .movSs
  List.range' (a - a % size) size
  maybe (void (monitorOperand seg addressSize address))
  pure options
  requireTsc
  setOnlyFlag .cf (← anyBool)
  udIf (← MsrSwitch.noMonitor.applies)
  when ((← regs).cpl != ring0) do
  when (← regs).trapPending do
  when (← startRegs).systemFlags.rf do when (← skipsDebug) setResumeFlag
  when (← upperRcxSet) (unlessShown .mwaitIgnoresUpperRcx gp)
  when options.monitorless (setMonitored [])
  when waits (unlessTrapped (shows .steppedWaitStops) (wait options.breaksWhenMasked))
  | .monitor seg addressSize => do
  | .monitorx seg addressSize => armMonitor seg addressSize
  | .mwait => do
  | .mwaitx => do
  | .tpause control | .umwait control => userWait control
  | .umonitor seg addressSize address => do
-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-! Waiting for a store, an interrupt or a time. -/
/-- A hypervisor may skip MONITOR or MWAIT and the checks of its operands. -/
/-- A hypervisor that performs the wait need not show `waitSkipsDebug`. -/
/-- Each option needs a feature. -/
/-- ECX of MWAIT and MWAITX. -/
/-- MONITOR and MONITORX. The old watch ends in a step of its own, so that a new watch on the same
/-- No wait begins while a trap is put off. -/
/-- Only MWAITX has a timer. -/
/-- RF may stay set, and a pending trap may wait as after a load of SS. -/
/-- The aligned line of the smallest size in CPUID leaf 5, or one byte. SDM 3A 11.10.5. -/
/-- The check may be skipped, since MSR 123H can turn UMONITOR off. SDM 4 Table 2-2. -/
@[expose] public section
abbrev WaitOptions := Bits 32
def armMonitor (seg : Seg) (addressSize : Size16Up) : Sem Unit := do
def CpuModel.monitorLine (c : CpuModel) (a : PAddr) : Loc :=
def maySkipDebug : Sem Unit := do
def monitorOperand (seg : Seg) (addressSize : Size16Up) (address : Gpr) : Sem Loc := do
def requireMonitor : Sem Unit := do
def skippedByHost : Sem Bool := do anyBoolIf ((← cpu).has .hypervisor)
def skipsDebug : Sem Bool := do return (← shows .waitSkipsDebug) && !(← skippedByHost)
def untimedWait (options : WaitOptions) : Sem Unit := do
def upperRcxSet : Sem Bool := do return (← regs).in64BitMode && (← gpr .rcx) &&& high32 != 0#64
def userMonitorOperand (seg : Seg) (addressSize : Size16Up) (address : Gpr) : Sem Unit :=
def userWait (control : Gpr) : Sem Unit := do
def WaitInstr.run : WaitInstr → Sem Unit
def waitOptions (known : List (Nat × Feature)) : Sem WaitOptions := do
def WaitOptions.breaksWhenMasked (x : WaitOptions) : Bool := x.bit 0
def WaitOptions.monitorless (x : WaitOptions) : Bool := x.bit 2
def WaitOptions.timed (x : WaitOptions) : Bool := x.bit 1
end Insn
end X86
line starts afresh. -/
module
namespace Insn
namespace X86
open Sem
public import X86.Insn.ReadWrite
public import X86.Msr.Msr
public import X86.Sem.Breakpoint
public import X86.Sem.Progress
public import X86.Syntax.System
