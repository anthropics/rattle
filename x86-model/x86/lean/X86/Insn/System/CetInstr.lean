-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
module

public import X86.Sem.ShadowFrame
public import X86.Sem.Fault
public import X86.Syntax.System
public import X86.Insn.ReadWrite

/-! Managing the shadow stack. To switch stacks, RSTORSSP takes a token from the new stack and
SAVEPREVSSP leaves one on the old. In a token, bit 0 marks 64-bit mode, and bit 1 marks the token
that RSTORSSP leaves for SAVEPREVSSP. SDM 1 18.2.5, APM 2 18.10. -/

@[expose] public section
namespace X86.Insn
open Sem

def requireShadowStack : Sem Unit := do udIf (!(← regs).shadowActive)

/-- SDM 2B RDSSP does not exclude the 8086 modes. -/
def readsShadow : Sem Bool := do
  let r ← regs
  if r.shadowEnabled && r.in8086Mode then shows .rdsspIn8086Mode else pure r.shadowActive

def requireSupervisorShadowStack : Sem Unit := do
  let r ← regs
  udIf (r.cr4.fred || !{ r with cpl := ring0 }.shadowActive)
  requireCpl0

/-- AMD may raise #GP, even for SS, if the segment cannot be written or has a system type.
A writable one that a host left absent is not modelled. `spareBits` has the present bit (7) and the
write bit (1) only for system and unusable segments. -/
def checkOperandSegment (seg : Seg) : Sem Unit := do
  let r ← regs
  let s := r.segment seg
  when (!r.in64BitMode && (← quirk .narrowCetDiffers)) do
    let system := s.spareBits.bit 7
    let absentWritable := !s.readable && s.spareBits.bit 1
    mayGpIf (!s.writable || system)
    when absentWritable (maybe (stuck .system))

/-- Alignment is checked first under `first`, else after the first byte or the whole operand. A tag
may be dropped, kept or refused. -/
def alignedAddress (first : Choice) (a : Address) (bytes : Nat) : Sem (Bits 64) := do
  checkOperandSegment a.seg
  let whole ← linearStart a
  when (whole.toNat % bytes != 0) do
    whenShown first gp
    void (linearAddress a.seg (← effectiveAddress a) 1 .shadowWrite)
    maybe gp
  let la ← linearAddress a.seg (← effectiveAddress a) bytes .shadowWrite
  when (whole != la) (maybe (raise (Segmentation.fault a.seg)))
  gpIf (la.toNat % bytes != 0)
  if whole == la then pure la else anyOf la [whole]

/-- Where the token that restores `ssp` is kept. -/
def tokenSlot (ssp : Bits 64) : Bits 64 := (ssp &&& ~~~7#64) - 8#64

def restoreToken (r : Regs) (ssp : Bits 64) : Bits 64 := ssp.splice 0 (Bits.ofBool 2 r.in64BitMode)

def previousToken (r : Regs) : Bits 64 := (restoreToken r r.ssp).setBit 1 true

/-- CF reports four bytes of padding, which 64-bit code never has. -/
def popPadding : Sem Unit := do
  let r ← regs
  when r.flags.cf do
    gpIf r.in64BitMode
    gpIf ((← loadShadow 32 r.ssp) != 0#32)
