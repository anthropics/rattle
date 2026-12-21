




















    raise (.controlProtection (← anyOf .farReturn [.nearReturn]))
  addSsp 8#64
  ApicMsr.icr.write (d.destination a.x2Mode ++ Bits.zext 32 d.notificationVector)
  else if d.slice 40 8 == 0xFF#8 then Bits.allOnes 32 else Bits.zext 32 (d.slice 40 8)
  gpIf (!Uitte.valid entry)
  gpIf (!Upid.valid old)
  gpIf (Bits.ult (Bits.zext 64 u.uittSize) index)
  if d.valid then d ||| Bits.ofFlags 128 [(0, d.wantsNotification), (64 + vector, true)] else d
  if x2Mode then d.slice 32 32
  jump rip
  let (rip, rflags, rsp) ← par (stackWord .b64 0) (par (stackWord .b64 8) (stackWord .b64 16))
  let a ← ask .readApic
  let enabled := v.bit 1 || !(← cpu).has .uiretUif
  let entry ← loadAs .bytewise 128 loc
  let explicit := if r.systemFlags.ac && !r.inUserMode then [Privilege.supervisor true] else []
  let g := SystemFlags.ofBits v
  let loc ← locateForSend ((u.uittAddr &&& ~~~15#64) + (index <<< 4)) .read
  let old ← implicitRmw receiver (Upid.post · (Uitte.vector entry))
  let r ← regs
  let r ← regs
  let receiver ← locateForSend (Uitte.upidAddress entry) .write
  let u := (← regs).uintr
  loadUserFlags rflags
  locateLinear r la 16 ⟨kind, ← anyOf .implicit explicit, .b64⟩ gp
  match i with
  setFlags fun _ => .ofBits v
  setGpr .rsp rsp
  setSystemFlags fun f => { f with tf := g.tf, nt := g.nt, rf := g.rf, ac := g.ac, id := g.id }
  setUintr fun u => { u with uif := enabled }
  udIf (!r.cr4.uintr)
  udIf (!u.maySend)
  when ((← loadShadow 64 (← regs).ssp) != rip) do
  when (Upid.wantsNotification old) (notify old)
  when (← regs).shadowActive (popShadowReturn rip)
  | .clui => setUintr fun u => { u with uif := false }
  | .senduipi index => execSenduipi Upid.notify (r.gpr.get index)
  | .stui => setUintr fun u => { u with uif := true }
  | .testui => setOnlyFlag .cf r.uintr.uif
  | .uiret => execUiret
-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-! Masking, sending and returning from user interrupts. SDM 3A 9.6 to 9.8. -/
/-- A mismatch may be reported as a near return (Intel erratum SPR58). -/
/-- A receiver's descriptor. Bit 0 says that a notification is on its way and bit 1 suppresses
/-- An entry of the target table. SDM 3A 9.8. -/
/-- An invalid descriptor is left as it is. -/
/-- Below level 3, the AC flag may let these accesses reach user pages. SDM 3A 4.2. -/
/-- In xAPIC mode an ID has 8 bits, and FFH is a broadcast. SDM 2 SENDUIPI, 3A 13.6.2.1. -/
/-- The flags that belong to the kernel are kept. With `uiretUif`, user interrupts stay masked if
/-- The notification is a command to the interrupt controller. -/
/-- The valid bit is set, reserved bits are clear and the descriptor is aligned. -/
@[expose] public section
abbrev Uitte := Bits 128
abbrev Upid := Bits 128
bit 1 is clear. -/
def execSenduipi (notify : Upid → Sem Unit) (index : Bits 64) : Sem Unit := do
def execUiret : Sem Unit := do
def loadUserFlags (v : Bits 64) : Sem Unit := do
def locateForSend (la : Bits 64) (kind : AccessKind) : Sem Loc := do
def popShadowReturn (rip : Bits 64) : Sem Unit := do
def UintrInstr.run (i : UintrInstr) : Sem Unit := do
def Uitte.upidAddress (e : Uitte) : Bits 64 := e.lane 64 1
def Uitte.valid (e : Uitte) : Bool := e.slice 0 8 == 1#8 && e.slice 14 56 == 0#56
def Uitte.vector (e : Uitte) : Nat := e.field 8 6
def Upid.destination (d : Upid) (x2Mode : Bool) : Bits 32 :=
def Upid.notificationVector (d : Upid) : Bits 8 := d.slice 16 8
def Upid.notify (d : Upid) : Sem Unit := do
def Upid.post (d : Upid) (vector : Nat) : Upid :=
def Upid.valid (d : Upid) : Bool := d.slice 2 14 == 0#14 && d.slice 24 8 == 0#8
def Upid.wantsNotification (d : Upid) : Bool := d.slice 0 2 == 0#2
end X86.Insn
module
namespace X86.Insn
open Sem
public import X86.Insn.General.SegmentInstr
public import X86.Msr.ApicMsr
public import X86.Syntax.System
them. The upper half is the set of posted vectors. SDM 3A Table 9-1. -/
