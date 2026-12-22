



















    else if 1 <ᵇ t.retries && t.earliest ≤ᵇ now then anyBool
    else showsIf .instructionTimesOut (t.earliest ≤ᵇ now)
    if 1 <ᵇ t.chained && t.latest ≤ᵇ now then pure true
    let allowed := (g.vmcs.get timeoutControl).toNat * ratio.ebx.toNat / max 1 ratio.eax.toNat
    let latest := max now t.earliest + (← anyBits 64).toNat
    let lost := (← anyBits 64).toNat * (← timerPeriod)
    let now ← askPlatform .clock
    let now ← askPlatform .clock
    let now ← askPlatform .clock
    let period ← timerPeriod
    let period ← timerPeriod
    let phase := ((← regs).timeStamp now).toNat % period
    let ratio := (← cpu).crystalLeaf
    let t := (g.timeout.filter fun _ => stopped.isNone).getD ⟨now + allowed, 0, 0, 0⟩
    let time ← askPlatform .clock
    match a.preemptionTimer with
    persistGuest { g with deepWait := some ⟨← askPlatform .clock, time⟩ }
    persistGuest { g with timeout := some { t with latest := latest, chained := 0 } }
    pure (.due (time + (← g.timerCount) * period - (← anyUpTo (period - 1))))
    pure (GuestTlb.allowedBut ⟨0, acc, .direct, writeBackType⟩ .timedOut)
    pure [(preemptionTimer, Bits.ofNat 64 ((time - (← askPlatform .clock) + period - 1) / period))]
    setTimer (· + lost)
    setTimer fun time => now + (time - now + period - 1) / period * period - phase
    | .due time => { a with preemptionTimer := .due (f time) }
    | _ => a
  else ask (.translate la acc)
  else if given == 0#64 then pure .expired else do
  else pure (given - lost)
  else pure false
  if !g.vmcs.has .preemption || lost then pure .stopped
  if g.vmcs.has .preemption then do pure ((← ask .readApic).preemptionTimer == .expired)
  if hidden || (← shows .timerLossFree) then do pure (given - (← anyUpTo lost))
  if ← timesOut g.timeout then
  let crystal := ratio.eax.toNat * (← timerPeriod)
  let given := (g.vmcs.get preemptionTimer).toNat
  let given := g.vmcs.get preemptionTimer
  let hidden := ratio.eax == 0#32 || ratio.ebx == 0#32
  let lost := ((← askPlatform .clock) - w.since) / period + 1
  let lost := if hidden then given / 2 ^ 15 else given - ticks * ratio.ebx.toNat / crystal
  let lost ← showsIf .timerOfOneStalls (given == 1#64)
  let old := (← regs).tscAdjust
  let period ← timerPeriod
  let period ← timerPeriod
  let ratio := (← cpu).crystalLeaf
  let ticks := given * (2 ^ 16 * crystal / ratio.ebx.toNat) / 2 ^ 16 % 2 ^ 32
  m
  match (← ask .readApic).preemptionTimer with
  pure { g with deepWait := none }
  Sem.forM endDeepWait g.deepWait.toList
  Sem.forM endDeepWait g.deepWait.toList
  setGuest { g with timeout := (g.timeout.filter fun _ => again).map Timeout.retried }
  setTimer (min (w.due + lost * period))
  when (g.vmcs.has .instructionTimeout && !(g.timeout.isSome && g.trapDue (← regs))) do
  whenShownIf .timerFollowsCounter ((← regs).tscAdjust != old) do
  writeApic fun a =>
  | .due time => do
  | .due time => do
  | .expired => pure [(preemptionTimer, 0#64)]
  | .stopped => do pure [(preemptionTimer, ← anyWithin 1#64)]
  | _ => pure ()
  | none => pure false
  | some t => do
-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-! The preemption timer and the instruction time-out. SDM 3C 27.6.24 and 28.5.1. -/
/-- A write to the counter may move the times at which the timer counts. -/
/-- An instruction that times out unwinds as if the host had refused an access. -/
/-- Processors may count ticks of the crystal clock in 32 bits, which rounds the value down and
/-- The first count may be short. -/
/-- The preemption timer may stand still in states deeper than C2. SDM 3C 28.5.1. -/
/-- The ticks of the time-stamp counter for each count of the timer. SDM 3D A.6. -/
/-- The time allowed is in cycles of the crystal clock (SDM 3C 27.6.24), and is zero if CPUID does
/-- The time runs on if the instruction has to run again. -/
/-- The time-stamp counter makes EBX / EAX ticks in a cycle of the crystal clock. -/
/-- The timer lost no more counts than the wait can hold. -/
@[expose] public section
def awoken : Sem VmxGuest := do
def CpuModel.crystalLeaf (c : CpuModel) : CpuidResult := c.cpuid 0x15 0
def endDeepWait (w : DeepWait) : Sem Unit := do
def endTimeout (again : Bool) : Sem Unit :=
def expired : Sem Bool := do
def keepingTimer (m : Sem Unit) : Sem Unit := do
def setTimer (f : Nat → Nat) : Sem Unit :=
def startDeepWait : PreemptionTimer → Sem Unit
def startTimeout (stopped : Option Stop) : Sem Unit := do
def startTimer : Sem PreemptionTimer := do
def timeLeft : Sem VmcsFields := do
def timerCount : Sem Nat := do
def timerPeriod : Sem Nat := do return 2 ^ (← cpu).vmx.timerRate
def timesOut : Option Timeout → Sem Bool
def translate (la : Bits 64) (acc : Access) : Sem Translation := do
end VmxGuest
end X86
module
namespace VmxGuest
namespace X86
not give their length. It starts again after a wait. The chain of exceptions is counted afresh,
open Insn Sem Virt Vmcs
public import X86.Machine.Guest.GuestPaging
public import X86.Virt.Vmx.Format
unless a trap is due. -/
variable (g : VmxGuest)
wraps large ones (Intel erratum EMR158). -/
