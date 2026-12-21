





























        event := ← g.signalWord e, nextRip := some (← regs).rip })
      g.startDeepWait (← ask .readApic).preemptionTimer
      u.numbers).any id)
      { VmxExit.qualified VmxExit.exception (← info) with
    ((eptPointer, pointer) :: if c.vmx.hasField eptpIndex then [(eptpIndex, k)] else [])
    (exitWith VmxExit.vmfunc .nothing)
    (notifyHost (.delivering (.software .interrupt vector) (← regs).rip))
    checksOf (.far i)
    Delivery.enter call
    exitWith code (← ExitReport.memory a)
    exitWith VmxExit.io (← portReport u i)
    g.mayDropNoted
    g.mayDropNoted
    g.throughApic .other u.port.authorize
    i.run
    lift (.exit .resume)
    modifyRegs (set true r.debug.debugCtl.afterDebugException)
    persistGuest { g with oneElement := true }
    persistResumeFlag
    privilegedState
    pure ((← Sem.mapM (fun k => mapBit (g.vmcs.get (ioBitmapA + 2 * (k / 2 ^ 15))) (k % 2 ^ 15))
    requireXsave
    Sem Unit := do
    vmExit (.vmx
    WaitInstr.mwait.run
    when (waits && ![0, 15].contains ((← gpr .rax).field 4 4)) do
    x
    { s with systemFlags.tf := tf, debug.debugCtl := c }
  ((m c r).mapSaved undo).bind fun x => .ret ((), undo x.2)
  adoptCached
  beforeFault (void (Vme.takes vector))
  checkLeases
  checksOf (.wait .mwait)
  commit
  else do
  else do
  else g.setShadowVmcs a (shadow.set instructionError number)
  else if u.numbers.any (2 ^ 16 ≤ᵇ ·) then pure true
  else onFault (if g.vmcs.has .monitorTrap then stepped m else m) g.retryElement
  exitWith VmxExit.tdcall .nothing
  if !(← regs).cr4.fred then do
  if !g.vmcs.has .ioBitmaps then pure (g.vmcs.has .ioExiting)
  if g.oneElement then stepped (g.throughApic .basic m)
  if g.vmcs.has ⟨functionControls, n⟩ then g.switchEptp else exitWith VmxExit.vmfunc .nothing
  if g.vmcs.iretKeepsBlocking then undoing (fun r => { r with nmiBlocked := blocked }) m else m
  if ← shows .vmxOptionsReportFree then g.setField instructionError number
  let blocked := (← regs).nmiBlocked
  let c ← cpu
  let e ← readNative number
  let ended ← if (← regs).monitored.isEmpty then pure true else anyBool
  let first := (same.map (·.first)).getD now
  let k := Bits.zext 64 (← readGpr .b32 .rcx)
  let masked := options.breaksWhenMasked && !(← regs).systemFlags.ie
  let n := (← readGpr .b32 .rax).toNat
  let nested := (v.space (← regs) c.vmx.eptVpid).nested
  let now ← askPlatform .clock
  let number := Bits.ofNat 64 error
  let old ← orStuck (← regs).paging.space
  let options : WaitOptions ← readGpr .b32 .rcx
  let pointer ← loadPhysical 64 ((g.vmcs.get eptpList).toNat + 8 * k.toNat)
  let r ← regs
  let r ← regs
  let same := g.pauses.filter fun p => now - p.last ≤ᵇ (g.vmcs.get pauseGap).toNat
  let sameWalk := EptPointer.levels pointer == EptPointer.levels (g.vmcs.get eptPointer)
  let set := fun (tf : Bool) (c : DebugCtl) (s : Regs) =>
  let stepped := fun (x : Sem Unit) => undoing (set r.systemFlags.tf r.debug.debugCtl) do
  let ts := (← regs).cr0.ts
  let u ← portUse i
  let v := g.vmcs.setAll
  let waits := !(← regs).monitored.isEmpty || options.monitorless
  match g.vmcs.shadowVmcs with
  nmIf (ts && !(← showsIf .exitBeforeDeviceFault ts))
  privilegedState
  pure (.value (Bits.ofBool 64 !ended))
  raise e
  requireCpl0
  requireCpl0
  requireCpl0
  setGuest { g with pauses := some ⟨first, now⟩ }
  setGuest { g with root := g.root.hold a v }
  setGuest { g with vmcs := v }
  setOnlyFlag .zf true
  setVirt fun s => { s with space := { old with nested := nested } }
  udIf (!g.vmcs.has .functions || 63 <ᵇ n)
  udIf (!r.cr4.kl || !r.cr4.osfxsr || r.cr0.em)
  unlessShown .guestSwitchKeepsPrefetch discardPrefetch
  when (!(masked && g.awaitsInterruptWindow)) do
  when (!(← cpu).vmx.allows .seamWidth) udUnlessHidden
  when (!g.vmcs.has .shadowing || e >>> 15 != 0#64) exit
  when (!sameWalk || !c.acceptsEptPointer pointer)
  when ((g.vmcs.get field).bit (min (← readGpr .b32 .rax).toNat 63)) (exitWith code .nothing)
  when ((g.vmcs.get pauseWindow).toNat <ᵇ now - first) (exitWith VmxExit.pause .nothing)
  when ((← readEdxEax) &&& (← regs).xss &&& g.vmcs.get xssExiting != 0#64) do
  when (512 ≤ᵇ k.toNat) (exitWith VmxExit.vmfunc .nothing)
  when (g.catches (Bits.zext 64 e.vector)) do
  when (g.vmcs.has .pauseExiting) (exitWith VmxExit.pause .nothing)
  when (g.vmcs.has .pauseLoopExiting && (← regs).cpl == ring0) g.timePause
  when (g.vmcs.has .tprShadow && e.reachesApic) do
  when (old.asid == 0#32) (changeTlb (.flush .withoutVpids))
  when (← g.portExits u) do
  when (← mapBit (g.vmcs.get bitmap) e.toNat) exit
  | .ask (.persist g) k => .ask (.persist fun r => f (g r)) fun a => mapSaved f (k a)
  | .ask q k => .ask q fun a => mapSaved f (k a)
  | .ins _ size _ => (ExitReport.port u).string .es .rdi size []
  | .outs _ seg size _ => (ExitReport.port u).string seg .rsi size [(.segment, seg.number)]
  | _ => pure (.port u)
  | none => VmxRoot.vmFailInvalid
  | some a => do m a (← g.root.activated a)
  | t => t
-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-! Instructions whose treatment in a guest takes several steps. SDM 3C 28.1.3, 28.3, 28.5.2 and
/-- A fault on the redirection map comes during the event's delivery. SDM 3C 30.2.4. -/
/-- A long gap starts a new loop, and a long loop exits. -/
/-- A processor with SEAM offers this control. SDM 3C 35.1.3. -/
/-- A store or an event may have ended the watch. -/
/-- A wait for a masked interrupt is skipped if the host wants to deliver one. Only hints 0 and 15
/-- Only function 0 can be enabled. -/
/-- Run `m` on the shadow VMCS, unless the bitmap asks for the exit. SDM 3C 28.1.3. -/
/-- Run `m`, and let `undo` take back some of its changes however it ends. -/
/-- Start again from the element that reached the APIC-access page. -/
/-- The last bit of the field stands for all higher numbers in EAX. -/
/-- The manual does not say which VMCS notes the error. -/
/-- The same program, with `f` after each change to the saved registers. -/
/-- The top entries of PAE paging stay as they are. -/
/-- Under the monitor trap flag a repeated instruction does one element, as under TF. -/
/-- With FRED a system call is an event. SDM 3C 30.2.4. -/
28.5.7. -/
@[expose] public section
def armed : Sem ExitReport := do
def enterKernel (i : FarInstr) (call : Interrupt) : Sem Unit := do
def execMwait : Sem Unit := do
def execVmfunc : Sem Unit := do
def exitIfListed (field code : Nat) : Sem Unit := do
def interceptPort (i : PortInstr) : Sem Unit := do
def interceptTrap (e : Interrupt) (info : Sem (Bits 64)) : Sem Unit := do
def keepingNmiBlocked (m : Sem Unit) : Sem Unit := do
def oneRound (m : Sem Unit) : Sem Unit := do
def pause : Sem Unit := do
def portExits (u : PortUse) : Sem Bool :=
def portReport (u : PortUse) : PortInstr → Sem ExitReport
def privilegedState : Sem Unit := do
def Prog.mapSaved {α : Type} (f : Regs → Regs) : Prog α → Prog α
def readRedirection (vector : Bits 8) : Sem Unit := do
def requireLoadiwkey : Sem Unit := do
def retryElement (e : Exception) : Sem Unit := do
def setShadowVmcs (a : PAddr) (v : Vmcs) : Sem Unit :=
def shadowed (bitmap : Nat) (number : Gpr) (exit : Sem Unit) (m : PAddr → Vmcs → Sem Unit) :
def supervisorState (code : Nat) (a : Address) : Sem Unit := g.needing .enableXsaves do
def switchEptp : Sem Unit := do
def tdcall : Sem Unit := do
def timePause : Sem Unit := do
def Virt.undoing (undo : Regs → Regs) (m : Sem Unit) : Sem Unit := fun c r =>
def vmFailValid (a : PAddr) (shadow : Vmcs) (error : Nat) : Sem Unit := do
end VmxGuest
end X86
module
namespace VmxGuest
namespace X86
open Insn Sem Virt Vmcs
public import X86.Virt.Vmx.ApicAccess
public import X86.Virt.Vmx.Msr
surely name a shallow state. -/
variable (g : VmxGuest)
