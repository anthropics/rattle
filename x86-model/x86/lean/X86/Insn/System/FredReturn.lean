















    (.controlProtection .farReturn)
    (fun x => (SystemFlags.ofBits x).iopl == ring0) (fun x => x.slice 0 2 == ring3)
    (fun x => x >>> 19 == 0#64 && x.slice 0 16 == r.cs.selector.toBits) (fun _ => true)
    (fun x => x.slice 0 16 == r.ss.selector.toBits)
    (modifyRegs fun s => { s with interruptShadow := .sti })
    let (code, stack) ← parLocking (returnCode cs) (loadStack ss)
    modifyRegs fun s => { s with cpl := ring3 }
    setCode (if usual cs 0#13 then .flatCode32 cs ring3 else .flatCode64 cs ring3) ring3
    setCode code ring3
    setSegment .ss (.flatData ss ring3)
    setSegment .ss stack
  (Flags.ofBits x).toBits ||| { SystemFlags.ofBits x with vm := false }.toBits == x
  (rip cs rflags rsp ss : Bits 64)
  else do
  f.finish
  f.finish
  gpIf (!(← cpu).canonical ssp)
  gpIf (!valid x)
  gpIf (old.fred.config.level != 0#2)
  gpIf (← regs).sspTooHigh
  if usual ss 1#13 && (usual cs 0#13 || usual cs 2#13) then do
  jump (r.addressWidth.wrap f.rip)
  jump f.rip
  let ((rip, cs), rflags, rsp, ss) ← par (par (word 1 rip) (word 2 cs)) (par flags stack)
  let f ← EventFrame.read (fun _ => true) (fun x => x >>> 16 == 0#64 && x.slice 0 2 == ring3)
  let f ← EventFrame.read (Segmentation.canonical r)
  let flags := word 3 fun x => validFlags x && rflags x
  let level := r.fred.config.level
  let old ← regs
  let r ← regs
  let r ← regs
  let r ← regs
  let r ← startRegs
  let ssp ← popShadowFrame r (f.cs.slice 16 48)
  let stack := par (word 4 fun _ => true) (word 5 fun x => x.slice 19 13 == 0#13 && ss x)
  let usual := fun (s : Selector) k => s.toBits == (r.star.user.plus k).toBits
  let x ← stackWord .b64 (8 * i)
  loadUserSegments (.ofBits (f.cs.slice 0 16)) (.ofBits (f.ss.slice 0 16))
  modifyRegs fun r => { r with nmiBlocked := r.nmiBlocked && !f.endsNmi }
  pure x
  pure ⟨rip, cs, rflags, rsp, ss⟩
  raiseIf (Bits.ult f.level level && r.fredSsp level != r.ssp + 24#64)
  raiseIf (old.shadowActive && old.ssp != old.fredSsp 0#2) (.controlProtection .farReturn)
  raiseIf (r.ssp.toNat % 8 != 0) (.controlProtection .farReturn)
  setGpr .rsp (r.addressWidth.wrap f.rsp)
  setGpr .rsp f.rsp
  setRflags f.rflags
  setSsp ssp
  stuckUnless (← quirk .fredDocumented)
  swapGs
  when (Bits.ult f.level r.fred.config.level) (modifyRegs (setFred (·.atLevel f.level)))
  when (f.endsCall && (← regs).systemFlags.tf) singleStepTrap
  when (f.followsSti && (SystemFlags.ofBits f.rflags).ie && r.interruptShadow != .sti)
  when f.awaitsEndbranch waitUnlessSuppressed
  when r.shadowActive (resumeShadow f)
  when r.shadowActive (setSsp (r.cet.plSsp.get ring3))
-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-! ERETS and ERETU return from an event delivered with FRED. Neither serializes. SDM 3A 8.4,
/-- `cs` and `ss` carry more bits above the selectors. -/
/-- A return to a lower level must leave this level's shadow stack empty. -/
/-- Each word may be checked before the others are read. -/
/-- The selectors SYSRET would load need no descriptors. -/
/-- The single-step trap of a system call or INT n comes after the return. -/
/-- Word `i` above the error code. -/
2A ERETS and ERETU. -/
@[expose] public section
def awaitsEndbranch (f : EventFrame) : Bool := f.cs.bit 18
def endsCall (f : EventFrame) : Bool := f.ss.bit 17
def endsNmi (f : EventFrame) : Bool := f.ss.bit 18
def execErets : Sem Unit := do
def execEretu : Sem Unit := do
def finish (f : EventFrame) : Sem Unit := do
def followsSti (f : EventFrame) : Bool := f.ss.bit 16
def level (f : EventFrame) : StackLevel := f.cs.slice 16 2
def loadUserSegments (cs ss : Selector) : Sem Unit := do
def read (rip cs rflags ss : Bits 64 → Bool) : Sem EventFrame := do
def resumeShadow (f : EventFrame) : Sem Unit := do
def validFlags (x : Bits 64) : Bool :=
def word (i : Nat) (valid : Bits 64 → Bool) : Sem (Bits 64) := do
end EventFrame
end X86.Insn
module
namespace EventFrame
namespace X86.Insn
open Sem
public import X86.Insn.System.FarTransfer
structure EventFrame where
