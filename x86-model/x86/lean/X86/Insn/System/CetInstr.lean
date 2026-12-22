















      checkPrevious token
      let la ← alignedAddress .wrussAlignedFirst dst size.bytes
      let token ← loadShadow 64 r.ssp
      popPadding
      storeShadow (token.splice 0 0#2 - 4#64) 0#32
      storeShadow (tokenSlot token) (restoreToken r token)
      storeShadow la (← readGpr size.size src)
    addSsp (Bits.ofNat 64 distance)
    addSsp 4#64
    addSsp 8#64
    execClrssbsy token
    gpIf ((← loadShadow 32 r.ssp) != 0#32)
    gpIf (r.ssp.toNat % 8 != 0)
    gpIf (ssp.toNat % 8 != 0)
    gpIf r.in64BitMode
    let absentWritable := !s.readable && s.spareBits.bit 1
    let distance := (← readGpr .b8 count).toNat * size.bytes
    let la ← alignedAddress .rstorsspAlignedFirst token 8
    let last := ssp + Bits.ofNat 64 (distance - size.bytes)
    let old ← lockedRmw (← locateShadow la 8 .shadowWrite) fun t => if valid t then previous else t
    let previous := previousToken r
    let r ← regs
    let r ← regs
    let ssp := (← regs).ssp
    let ssp ← mayNarrow ((← regs).cet.plSsp.get ring0)
    let system := s.spareBits.bit 7
    let valid := fun t => r.addressWidth.wrap t == restoreToken r t && tokenSlot t == la
    maybe gp
    mayGpIf (!s.writable || system)
    raiseIf (!valid old) (.controlProtection .rstorssp)
    readingAhead [scratch popPadding] do
    requireCpl0
    requireShadowStack
    requireShadowStack
    requireShadowStack
    requireShadowStack
    requireSupervisorShadowStack
    requireSupervisorShadowStack
    setOnlyFlag .cf (old.bit 2)
    setSsp la
    storeShadow (← alignedAddress .wrssAlignedFirst dst size.bytes) (← readGpr size.size src)
    takeToken ssp false (.controlProtection .setssbsy)
    udIf (!(← regs).cetControl.wrShStkEn)
    udIf (!(← regs).cr4.cet)
    udIn8086Mode
    void (inTurn .shadowOrderFree (loadShadow size.bits ssp) (loadShadow size.bits last))
    void (linearAddress a.seg (← effectiveAddress a) 1 .shadowWrite)
    when (← readsShadow) (writeGpr size.size dst (Bits.zext size.bits (← regs).ssp))
    when absentWritable (maybe (stuck .system))
    whenShown first gp
    withRegs { ← regs with cpl := ring3 } do
  checkOperandSegment a.seg
  gpIf (!token.bit 1 || r.addressWidth.wrap token != token)
  gpIf (la.toNat % bytes != 0)
  gpIf (← showsIf .saveprevsspChecksMode (token.bit 0 != r.in64BitMode))
  if r.shadowEnabled && r.in8086Mode then shows .rdsspIn8086Mode else pure r.shadowActive
  if whole == la then pure la else anyOf la [whole]
  let la ← linearAddress a.seg (← effectiveAddress a) bytes .shadowWrite
  let r ← regs
  let r ← regs
  let r ← regs
  let r ← regs
  let r ← regs
  let s := r.segment seg
  let valid ← markToken (← alignedAddress .clrssbsyAlignedFirst token 8) false
  let whole ← linearStart a
  requireCpl0
  setOnlyFlag .cf (!valid)
  udIf (r.cr4.fred || !{ r with cpl := ring0 }.shadowActive)
  unlessShownIf .clrssbsyKeepsStack (!valid) (setSsp 0#64)
  when (!r.in64BitMode && (← quirk .narrowCetDiffers)) do
  when (whole != la) (maybe (raise (Segmentation.fault a.seg)))
  when (whole.toNat % bytes != 0) do
  when r.flags.cf do
  | .clrssbsy token => do
  | .endbr32 => do when (!(← regs).in64BitMode) (setTracker .idle)
  | .endbr64 => do when (← regs).in64BitMode (setTracker .idle)
  | .incssp size count => do
  | .rdssp size dst => do
  | .rstorssp token => do
  | .saveprevssp => do
  | .setssbsy => do
  | .wrss size dst src => do
  | .wruss size dst src => do
-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-! Managing the shadow stack. To switch stacks, RSTORSSP takes a token from the new stack and
/-- Alignment is checked first under `first`, else after the first byte or the whole operand. A tag
/-- AMD may raise #GP, even for SS, if the segment cannot be written or has a system type.
/-- CF reports four bytes of padding, which 64-bit code never has. -/
/-- Only APM 3 SAVEPREVSSP checks the mode bit. -/
/-- SDM 2B RDSSP does not exclude the 8086 modes. -/
/-- Where the token that restores `ssp` is kept. -/
@[expose] public section
A writable one that a host left absent is not modelled. `spareBits` has the present bit (7) and the
def alignedAddress (first : Choice) (a : Address) (bytes : Nat) : Sem (Bits 64) := do
def CetInstr.run : CetInstr → Sem Unit
def checkOperandSegment (seg : Seg) : Sem Unit := do
def checkPrevious (token : Bits 64) : Sem Unit := do
def execClrssbsy (token : Address) : Sem Unit := do
def popPadding : Sem Unit := do
def previousToken (r : Regs) : Bits 64 := (restoreToken r r.ssp).setBit 1 true
def readsShadow : Sem Bool := do
def requireShadowStack : Sem Unit := do udIf (!(← regs).shadowActive)
def requireSupervisorShadowStack : Sem Unit := do
def restoreToken (r : Regs) (ssp : Bits 64) : Bits 64 := ssp.splice 0 (Bits.ofBool 2 r.in64BitMode)
def tokenSlot (ssp : Bits 64) : Bits 64 := (ssp &&& ~~~7#64) - 8#64
end X86.Insn
may be dropped, kept or refused. -/
module
namespace X86.Insn
open Sem
public import X86.Insn.ReadWrite
public import X86.Sem.Fault
public import X86.Sem.ShadowFrame
public import X86.Syntax.System
SAVEPREVSSP leaves one on the old. In a token, bit 0 marks 64-bit mode, and bit 1 marks the token
that RSTORSSP leaves for SAVEPREVSSP. SDM 1 18.2.5, APM 2 18.10. -/
write bit (1) only for system and unusable segments. -/
