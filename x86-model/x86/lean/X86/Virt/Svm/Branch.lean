
















    m
    when ((← f.taken) || (← showsIf .untakenBranchTraps f.conditional)) recordBranch
  (List.range 4).find? (PlatformMsr.lastBranchAndInt.first + · == index.toNat)
  disturb (~~~bitsBelow (← cpu).linearBits) x
  if r.followsBranches then recording i m else m
  let next := (← regs).rip
  let pair ← Sem.mapM branchRecord [(← startRegs).rip, (← regs).rip]
  let plain := r.rip != next && !i.switchedTask (← startRegs) r
  let r ← regs
  let r ← regs
  let sure ← recordsSurely
  m
  match i.control with
  persist Regs.forgetBranches
  pure ((← cpu).reports .lbrVirt && !(← regs).debug.debugCtl.toBits.bit 11)
  setVirt fun v => { v with branches := if sure then pair ++ v.branches.drop 2 else [] }
  when (r.debug.debugCtl.lbr && !r.runsPlainly && plain) recordBranch
  when (r.efer.svme != (← regs).efer.svme) (modifyRegs Regs.forgetBranches)
  | .farTransfer | .int | .syscall | .sysenter | .int1 | .uiret => recordingFar i m
  | .instruction | .exception (.debug _) | .accepted (.diverted _) _ => r
  | .near f => do
  | .xbegin | .mwait | .interruptible | .retried | .cfcmov _ | .plain => m
  | _ => r.beforeEvent
-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-! The four branch records, which are followed in guests and in the kernels of their hosts.
/-- A far transfer drops the records first. -/
/-- Recording exists, and no counter's interrupt can stop it. -/
/-- The bits above an address may hold flags. -/
/-- The registers from which the work at an entry point starts. -/
@[expose] public section
abbrev Regs.followsBranches (r : Regs) : Bool := r.efer.svme && r.debug.debugCtl.lbr
def branchNumber (index : Bits 32) : Option Nat :=
def branchRecord (x : Bits 64) : Sem (Bits 64) := do
def followingBranches (i : Instr) (m : Sem Unit) : Sem Unit := do
def readBranch (k : Nat) : Sem (Bits 64) := do orAny ((← regs).virt.branches.drop k).head?
def recordBranch : Sem Unit := do
def recording (i : Instr) (m : Sem Unit) : Sem Unit :=
def recordingFar (i : Instr) (m : Sem Unit) : Sem Unit := do
def recordsSurely : Sem Bool := do
def Regs.before (r : Regs) : EntryPoint → Regs
def Regs.beforeEvent (r : Regs) : Regs := if r.followsBranches then r.forgetBranches else r
def Regs.forgetBranches (r : Regs) : Regs := { r with virt.branches := [] }
end Virt
end X86
module
namespace Virt
namespace X86
open Insn Sem
public import X86.Insn.StepTrap
public import X86.Machine.Processor
public import X86.Virt.Common
Task switches and events other than #DB make them unknown. APM 2 13.1.6 and 15.23. -/
