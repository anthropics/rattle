-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
module

public import X86.Msr.ApicMsr
public import X86.Syntax.System
public import X86.Insn.General.SegmentInstr

/-! Masking, sending and returning from user interrupts. SDM 3A 9.6 to 9.8. -/

@[expose] public section
namespace X86.Insn
open Sem

/-- A mismatch may be reported as a near return (Intel erratum SPR58). -/
def popShadowReturn (rip : Bits 64) : Sem Unit := do
  when ((← loadShadow 64 (← regs).ssp) != rip) do
    raise (.controlProtection (← anyOf .farReturn [.nearReturn]))
  addSsp 8#64

/-- The flags that belong to the kernel are kept. With `uiretUif`, user interrupts stay masked if
bit 1 is clear. -/
def loadUserFlags (v : Bits 64) : Sem Unit := do
  let g := SystemFlags.ofBits v
  let enabled := v.bit 1 || !(← cpu).has .uiretUif
  setFlags fun _ => .ofBits v
  setSystemFlags fun f => { f with tf := g.tf, nt := g.nt, rf := g.rf, ac := g.ac, id := g.id }
  setUintr fun u => { u with uif := enabled }

def execUiret : Sem Unit := do
  let (rip, rflags, rsp) ← par (stackWord .b64 0) (par (stackWord .b64 8) (stackWord .b64 16))
  jump rip
  when (← regs).shadowActive (popShadowReturn rip)
  loadUserFlags rflags
  setGpr .rsp rsp

/-- A receiver's descriptor. Bit 0 says that a notification is on its way and bit 1 suppresses
them. The upper half is the set of posted vectors. SDM 3A Table 9-1. -/
abbrev Upid := Bits 128

def Upid.valid (d : Upid) : Bool := d.slice 2 14 == 0#14 && d.slice 24 8 == 0#8

def Upid.wantsNotification (d : Upid) : Bool := d.slice 0 2 == 0#2

def Upid.notificationVector (d : Upid) : Bits 8 := d.slice 16 8

/-- An invalid descriptor is left as it is. -/
def Upid.post (d : Upid) (vector : Nat) : Upid :=
  if d.valid then d ||| Bits.ofFlags 128 [(0, d.wantsNotification), (64 + vector, true)] else d

