-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
module

public import X86.Virt.Vmx.ApicAccess
public import X86.Virt.Vmx.Msr

/-! Instructions whose treatment in a guest takes several steps. SDM 3C 28.1.3, 28.3, 28.5.2 and
28.5.7. -/

@[expose] public section
namespace X86
open Insn Sem Virt Vmcs

/-- The same program, with `f` after each change to the saved registers. -/
def Prog.mapSaved {α : Type} (f : Regs → Regs) : Prog α → Prog α
  | .ask (.persist g) k => .ask (.persist fun r => f (g r)) fun a => mapSaved f (k a)
  | .ask q k => .ask q fun a => mapSaved f (k a)
  | t => t

/-- Run `m`, and let `undo` take back some of its changes however it ends. -/
def Virt.undoing (undo : Regs → Regs) (m : Sem Unit) : Sem Unit := fun c r =>
  ((m c r).mapSaved undo).bind fun x => .ret ((), undo x.2)

namespace VmxGuest
variable (g : VmxGuest)

def portExits (u : PortUse) : Sem Bool :=
  if !g.vmcs.has .ioBitmaps then pure (g.vmcs.has .ioExiting)
  else if u.numbers.any (2 ^ 16 ≤ᵇ ·) then pure true
  else do
    pure ((← Sem.mapM (fun k => mapBit (g.vmcs.get (ioBitmapA + 2 * (k / 2 ^ 15))) (k % 2 ^ 15))
      u.numbers).any id)

def portReport (u : PortUse) : PortInstr → Sem ExitReport
  | .ins _ size _ => (ExitReport.port u).string .es .rdi size []
  | .outs _ seg size _ => (ExitReport.port u).string seg .rsi size [(.segment, seg.number)]
  | _ => pure (.port u)

def interceptPort (i : PortInstr) : Sem Unit := do
  let u ← portUse i
  when (← g.portExits u) do
    g.throughApic .other u.port.authorize
    exitWith VmxExit.io (← portReport u i)

/-- Start again from the element that reached the APIC-access page. -/
def retryElement (e : Exception) : Sem Unit := do
  when (g.vmcs.has .tprShadow && e.reachesApic) do
    persistGuest { g with oneElement := true }
    persistResumeFlag
    lift (.exit .resume)
  raise e

/-- Under the monitor trap flag a repeated instruction does one element, as under TF. -/
def oneRound (m : Sem Unit) : Sem Unit := do
  let r ← regs
  let set := fun (tf : Bool) (c : DebugCtl) (s : Regs) =>
    { s with systemFlags.tf := tf, debug.debugCtl := c }
  let stepped := fun (x : Sem Unit) => undoing (set r.systemFlags.tf r.debug.debugCtl) do
    modifyRegs (set true r.debug.debugCtl.afterDebugException)
    x
  if g.oneElement then stepped (g.throughApic .basic m)
  else onFault (if g.vmcs.has .monitorTrap then stepped m else m) g.retryElement

/-- A long gap starts a new loop, and a long loop exits. -/
def timePause : Sem Unit := do
  let now ← askPlatform .clock
  let same := g.pauses.filter fun p => now - p.last ≤ᵇ (g.vmcs.get pauseGap).toNat
  let first := (same.map (·.first)).getD now
  when ((g.vmcs.get pauseWindow).toNat <ᵇ now - first) (exitWith VmxExit.pause .nothing)
  setGuest { g with pauses := some ⟨first, now⟩ }

def pause : Sem Unit := do
  when (g.vmcs.has .pauseExiting) (exitWith VmxExit.pause .nothing)
  when (g.vmcs.has .pauseLoopExiting && (← regs).cpl == ring0) g.timePause

/-- A store or an event may have ended the watch. -/
def armed : Sem ExitReport := do
  let ended ← if (← regs).monitored.isEmpty then pure true else anyBool
  pure (.value (Bits.ofBool 64 !ended))

/-- A wait for a masked interrupt is skipped if the host wants to deliver one. Only hints 0 and 15
surely name a shallow state. -/
def execMwait : Sem Unit := do
  let options : WaitOptions ← readGpr .b32 .rcx
  let masked := options.breaksWhenMasked && !(← regs).systemFlags.ie
  let waits := !(← regs).monitored.isEmpty || options.monitorless
  checksOf (.wait .mwait)
  when (!(masked && g.awaitsInterruptWindow)) do
    when (waits && ![0, 15].contains ((← gpr .rax).field 4 4)) do
      g.startDeepWait (← ask .readApic).preemptionTimer
    WaitInstr.mwait.run

def interceptTrap (e : Interrupt) (info : Sem (Bits 64)) : Sem Unit := do
  when (g.catches (Bits.zext 64 e.vector)) do
    vmExit (.vmx
      { VmxExit.qualified VmxExit.exception (← info) with
