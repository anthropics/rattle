















      (setSystemFlags fun f => { f with tf := true })
      ++ (stack :: segments.map fun x => virtualSegment x.1 x.2).map (withRegs reader))
      pure (.ofBits (Bits.zext 16 (← stackWord .b32 (4 * slot))))
    ([virtualSegment .cs 1, virtualTarget]
    else pure .implicit
    else stackSelector .b32 (4 * slot)
    gpIf popped.tf
    let v ← stackWord .b32 12
    maybe gp
    pure false
    pure fun r => { r with gpr := r.gpr.set .rsp v }
    setVirtualFlag popped.ie
    when old.userCetEnabled (if ← quirk .narrowCetDiffers then maybe gp else gp)
    whenShownIf keepsTf (← startRegs).systemFlags.tf
    { f with tf := false, ie := f.ie && r.ioplSensitive, vif := f.vif && !r.ioplSensitive }
  Delivery.enter8086 { frame with rflags := r.pushfImage } (entry vector)
  else do quirkIf .narrowTaskRedirects (← task.redirects vector)
  else if ← shows .narrowTaskMapFree then do
  gpIf (on && (← regs).systemFlags.vip)
  gpIf (r.ioplSensitive && !(r.cr4.vme && size == .b16))
  gpIf (← showsIf .wideV86TargetRefused (v >>> 16 != 0#64))
  if r.inV86Mode && r.cr4.vme then redirects vector else pure false
  if task.size == .b32 then task.redirects vector
  let ac := (← regs).systemFlags.ac
  let allowed := do
  let byte ← task.table.read 8 offset.toNat (.generalProtection .zero)
  let frame := allInTurn .frameFaultsReorder
  let frame ← Delivery.savedFrame (.software .interrupt vector) r.cs.selector
  let offset := Bits.ofNat 32 (ports.toNat + vector.toNat / 8) - 32#32
  let old ← regs
  let ports ← task.table.ioMapBase
  let privilege ← if ← shows .v86VectorReadFree then anyOf Privilege.user [.supervisor ac]
  let r ← regs
  let r ← regs
  let r ← regs
  let reader := if ← anyBool then { old with systemFlags := { flags with vm := false } } else old
  let s ← if ← quirkIf .v86SegmentsWide (4 <ᵇ slot) then do
  let segments := [(Seg.ss, 4), (.es, 5), (.ds, 6), (.fs, 7), (.gs, 8)]
  let stack : Sem (Regs → Regs) := do
  let task ← Tss.current
  let v ← stackWord .b32 0
  load 32 (← lift (Physical.locate (Bits.zext 64 (vector ++ 0#2)) 4 ⟨.read, privilege, .b32⟩))
  modifyRegs fun r => { r with cpl := ring3 }
  notifyHost (.delivering (.software .interrupt vector) r.rip)
  notifyHost .delivered
  pure (!byte.bit (vector.toNat % 8))
  pure fun r => r.setSegment seg (.v86 s)
  pure fun r => { r with rip := v &&& 0xFFFF#64 }
  raiseIf (old.shadowActive && old.ssp.toNat % 8 != 0) (.controlProtection .farReturn)
  Sem.forM modifyRegs (← par allowed frame).2
  setSystemFlags fun f =>
  setSystemFlags fun f => { f with vif := on }
  when (← regs).ioplSensitive do
  when old.shadowActive (freeToken old old.ssp)
-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-! Virtual-8086 mode runs real-mode code at level 3. Without I/O privilege, instructions that use
/-- A 16-bit task has no map (SDM 3A 10.6), but chips read one. Only Intel's obey what they read. -/
/-- A map of 256 bits ends where the port map starts. A clear bit keeps INT n in this mode.
/-- SDM 2A IRET checks the offset and APM 3 IRET cuts it. -/
/-- Stay in the program and enter the handler that its vector table names. -/
/-- The frame of IRET continues with ESP and five selectors. SDM 2A IRET loads the `flags` before
/-- The program's vector table is at linear 0. Neither manual gives the privilege of the read. -/
@[expose] public section
def checkFlagAccess (size : Size) : Sem Unit := do
def iretToV86 (flags : SystemFlags) : Sem Unit := do
def restoreVirtualFlag (keepsTf : Choice) (popped : SystemFlags) : Sem Unit := do
def setVirtualFlag (on : Bool) : Sem Unit := do
def Tss.redirects (task : Tss) (vector : Bits 8) : Sem Bool := do
def virtualSegment (seg : Seg) (slot : Nat) : Sem (Regs → Regs) := do
def virtualTarget : Sem (Regs → Regs) := do
def Vme.deliver (vector : Bits 8) : Sem Unit := do
def Vme.entry (vector : Bits 8) : Sem (Bits 32) := do
def Vme.redirects (vector : Bits 8) : Sem Bool := do
def Vme.takes (vector : Bits 8) : Sem Bool := do
end Insn
end X86
it reads them, and APM 3 IRET after. Only the SDM refuses user CET. -/
module
namespace Insn
namespace X86
open Sem
public import X86.Insn.System.FarTransfer
the interrupt flag fault, or with CR4.VME use a virtual flag. SDM 3B 23.2 and 23.3, APM 2 8.10. -/
The offset wraps at 4 GB. -/
