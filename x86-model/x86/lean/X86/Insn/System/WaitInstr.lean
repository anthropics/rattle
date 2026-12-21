-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
module

public import X86.Msr.Msr
public import X86.Insn.ReadWrite
public import X86.Sem.Breakpoint
public import X86.Sem.Progress
public import X86.Syntax.System

/-! Waiting for a store, an interrupt or a time. -/

@[expose] public section
namespace X86

/-- The aligned line of the smallest size in CPUID leaf 5, or one byte. SDM 3A 11.10.5. -/
def CpuModel.monitorLine (c : CpuModel) (a : PAddr) : Loc :=
  let size := max 1 ((c.cpuid 5 0).eax.field 0 16)
  List.range' (a - a % size) size

namespace Insn
open Sem

def requireMonitor : Sem Unit := do
  udIf (← MsrSwitch.noMonitor.applies)
  when ((← regs).cpl != ring0) do
    udIf (← MsrSwitch.kernelOnlyMonitor.applies)
    udIf (!(← shows .userMonitor))

/-- A hypervisor may skip MONITOR or MWAIT and the checks of its operands. -/
def skippedByHost : Sem Bool := do anyBoolIf ((← cpu).has .hypervisor)

def upperRcxSet : Sem Bool := do return (← regs).in64BitMode && (← gpr .rcx) &&& high32 != 0#64

def monitorOperand (seg : Seg) (addressSize : Size16Up) (address : Gpr) : Sem Loc := do
  let r ← regs
  let offset := Bits.zext 64 (← readGpr addressSize.size address)
  if ← showsIf .monitorWatchesCode (seg == .cs && !r.in64BitMode && !r.cs.readable) then do
    let la ← linearAddress seg offset 1 .execute
    checkLass seg la 1 .read
    locatePages la 1 .read
  else locate seg offset 1 .read

/-- The check may be skipped, since MSR 123H can turn UMONITOR off. SDM 4 Table 2-2. -/
def userMonitorOperand (seg : Seg) (addressSize : Size16Up) (address : Gpr) : Sem Unit :=
  maybe (void (monitorOperand seg addressSize address))

/-- MONITOR and MONITORX. The old watch ends in a step of its own, so that a new watch on the same
line starts afresh. -/
def armMonitor (seg : Seg) (addressSize : Size16Up) : Sem Unit := do
  if ← skippedByHost then do
    orderLoads
    setMonitored []
  else do
    gpIf ((← readGpr .b32 .rcx) != 0#32)
    gpIf ((← upperRcxSet) && (← quirk .monitorChecksRcx))
    let loc ← monitorOperand seg addressSize .rax
    orderLoads
    persist fun r => { r with monitored := [] }
    setMonitored (loc.flatMap (← cpu).monitorLine)

