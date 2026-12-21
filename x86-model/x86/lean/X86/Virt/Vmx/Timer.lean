-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
module

public import X86.Machine.Guest.GuestPaging
public import X86.Virt.Vmx.Format

/-! The preemption timer and the instruction time-out. SDM 3C 27.6.24 and 28.5.1. -/

@[expose] public section
namespace X86
open Insn Sem Virt Vmcs

/-- The time-stamp counter makes EBX / EAX ticks in a cycle of the crystal clock. -/
def CpuModel.crystalLeaf (c : CpuModel) : CpuidResult := c.cpuid 0x15 0

namespace VmxGuest
variable (g : VmxGuest)

/-- The ticks of the time-stamp counter for each count of the timer. SDM 3D A.6. -/
def timerPeriod : Sem Nat := do return 2 ^ (← cpu).vmx.timerRate

def setTimer (f : Nat → Nat) : Sem Unit :=
  writeApic fun a =>
    match a.preemptionTimer with
    | .due time => { a with preemptionTimer := .due (f time) }
    | _ => a

/-- Processors may count ticks of the crystal clock in 32 bits, which rounds the value down and
wraps large ones (Intel erratum EMR158). -/
def timerCount : Sem Nat := do
  let given := (g.vmcs.get preemptionTimer).toNat
  let ratio := (← cpu).crystalLeaf
  let crystal := ratio.eax.toNat * (← timerPeriod)
  let ticks := given * (2 ^ 16 * crystal / ratio.ebx.toNat) / 2 ^ 16 % 2 ^ 32
  let hidden := ratio.eax == 0#32 || ratio.ebx == 0#32
  let lost := if hidden then given / 2 ^ 15 else given - ticks * ratio.ebx.toNat / crystal
  if hidden || (← shows .timerLossFree) then do pure (given - (← anyUpTo lost))
  else pure (given - lost)

/-- The first count may be short. -/
def startTimer : Sem PreemptionTimer := do
  let given := g.vmcs.get preemptionTimer
  let lost ← showsIf .timerOfOneStalls (given == 1#64)
  if !g.vmcs.has .preemption || lost then pure .stopped
  else if given == 0#64 then pure .expired else do
    let period ← timerPeriod
    let time ← askPlatform .clock
    pure (.due (time + (← g.timerCount) * period - (← anyUpTo (period - 1))))

/-- A write to the counter may move the times at which the timer counts. -/
def keepingTimer (m : Sem Unit) : Sem Unit := do
  let old := (← regs).tscAdjust
  m
  whenShownIf .timerFollowsCounter ((← regs).tscAdjust != old) do
    let period ← timerPeriod
    let now ← askPlatform .clock
    let phase := ((← regs).timeStamp now).toNat % period
    setTimer fun time => now + (time - now + period - 1) / period * period - phase

/-- The preemption timer may stand still in states deeper than C2. SDM 3C 28.5.1. -/
def startDeepWait : PreemptionTimer → Sem Unit
