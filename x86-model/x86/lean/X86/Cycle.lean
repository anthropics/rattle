














    && (r.cr4.pvi || (r.cr4.vme && !r.in64BitMode))
    { r with rip := r.addressWidth.wrap r.rip, interruptShadow := .none, systemFlags.rf := false }
  beforeFetch start
  checkBreakpoints
  else .vipFaults
  else if !r.inV86Mode && !r.cr4.pvi then .vmeCoversProtectedMode
  if r.inV86Mode && !r.cr4.vme then .pviCoversV86
  let start ← regs
  let trapFirst := r.trapDue && r.interruptShadow == .none
  modifyRegs fun r =>
  r.systemFlags.vif && r.systemFlags.vip && r.inUserMode
  run start (← fetch (subset start) [] [] (decode (← dialectOf start)))
  singleStep i start
  watchingAccesses i.trapChoice m
  when ((← i.stepTrap start) && (← regs).interruptShadow != .movSs) singleStepTrap
  whenShownIf (virtualInterruptChoice r) (virtualInterruptDue r && !trapFirst) gp
  | none => modifyRegs fun r => { r with rip := start.rip }
  | some i => i.runWithTraps start
-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-! One instruction cycle: fetch bytes at the instruction pointer, decode them, and run. -/
/-- A virtual interrupt is both pending and enabled. SDM 3A 2.3, 3B 23.3.2 and 23.4 and APM 2 8.10
/-- One cycle, stuck on encodings outside `subset`. `run` executes what was fetched. -/
/-- Raise the single-step trap if the instruction asks for it. A load of SS postpones it. -/
/-- Run a fetched instruction as `m`. The instruction pointer is past its last byte. -/
/-- Run what was fetched, or end the cycle with nothing done so that the next fetches again. -/
/-- The encodings a machine handles, given the starting registers, the bytes fetched and the
/-- The fault for a virtual interrupt comes after a trap that is due. -/
@[expose] public section
abbrev InstrSet := Regs → List Byte → Option Instr → Bool
def beforeFetch (r : Regs) : Sem Unit := do
def cycleWith (run : Regs → Option Instr → Sem Unit) (subset : InstrSet) : Sem Unit := do
def cycleWithin (subset : InstrSet) : Sem Unit := cycleWith runFetched subset
def Instr.runWithTraps (start : Regs) (i : Instr) : Sem Unit := i.runWithTrapsAs start i.run
def Instr.runWithTrapsAs (start : Regs) (i : Instr) (m : Sem Unit) : Sem Unit := do
def instructionCycle : Sem Unit := cycleWithin fun _ _ _ => true
def runFetched (start : Regs) : Option Instr → Sem Unit
def singleStep (i : Instr) (start : Regs) : Sem Unit := do
def virtualInterruptChoice (r : Regs) : Choice :=
def virtualInterruptDue (r : Regs) : Bool :=
differ on when this faults, so the test is wide. -/
end X86
instruction they encode, or `none` if they encode nothing. -/
module
namespace X86
open Decode Sem
public import X86.Decode.Decoder
public import X86.Decode.Extent
public import X86.Fetch
public import X86.Insn.Instr
public import X86.Insn.StepTrap
