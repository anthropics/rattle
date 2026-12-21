














    alignmentFault
    let admitted ← if r.cetControl.legIwEn then onLegacyPage else pure false
    persist (·.withTracker (if r.cetControl.suppressDis then .idle else .suppressed))
    raiseIf (!admitted) (.controlProtection .endbranch)
    Sem.forM (fun rip => maybe (checkFetch rip)) [r.rip, r.addressWidth.wrap ((← regs).rip - 1#64)]
    whenShownIf .endBeforeAlignment (!Segmentation.canonicalRange r la size) (maybe gp)
    { r with ssp := r.ssp.splice 0 (Bits.zext r.addressWidth.size.bits (r.ssp + delta)) }
  if low == ssp then pure ssp else anyOf ssp [low]
  let ac ← anyBoolIf (r.cr4.lass && everSet)
  let everSet := r.systemFlags.ac || (← startRegs).systemFlags.ac
  let explicit := Privilege.supervisor r.systemFlags.ac
  let kernel := if ← shows .legacyMapIgnoresAc then .implicit else explicit
  let la := width.wrap ((r.cetControl.legacyMap ++ 0#12) + Bits.ofNat 64 (page / 8))
  let loc ← locateLinear r la 1 ⟨.read, privilege, width⟩ gp
  let low := (← regs).addressWidth.wrap ssp
  let page := Bits.field (Segmentation.instructionStart r) 12 (r.cr4.linearBits - 12)
  let privilege := if r.inUserMode then .user else kernel
  let privilege := if r.inUserMode then Privilege.user else .supervisor ac
  let r ← regs
  let r ← regs
  let r ← startRegs
  let r ← startRegs
  let width := r.systemWidth
  load n (← locateShadow la (n / 8) .shadowRead)
  locateLinear r (r.addressWidth.wrap la) size ⟨kind, privilege, r.addressWidth⟩ gp
  modifyRegs fun r =>
  narrowSsp
  pure ((← load 8 loc).bit (page % 8))
  store (← locateShadow la (n / 8) .shadowWrite) v
  when ((← regs).cetControl.tracker != .suppressed) (setTracker .waiting)
  when r.awaitsEndbranch do
  when r.shadowActive do setSsp (← mayNarrow r.ssp)
  whenShownIf .shadowAlignmentChecked (checksAlignment r && la.toNat % size != 0) do
-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-! What calls, returns and indirect jumps do when control-flow enforcement is on. -/
/-- CR4.LASS reads the AC flag, which a transfer may change before or after this access. -/
/-- For an instruction that is not ENDBR. On a legacy page the wait ends and the instruction
/-- Where no check catches a pointer that is too high, its upper half stays or is cleared. -/
/-- Whether the legacy map marks the page of this instruction. SDM 1 18.3.6. -/
@[expose] public section
def addSsp (delta : Bits 64) : Sem Unit := do
def checkEndbranch : Sem Unit := do
def loadShadow (n : Nat) (la : Bits 64) : Sem (Bits n) := do
def locateShadow (la : Bits 64) (size : Nat) (kind : AccessKind) : Sem Loc := do
def mayNarrow (ssp : Bits 64) : Sem (Bits 64) := do
def narrowSsp : Sem Unit := do
def onLegacyPage : Sem Bool := do
def setSsp (ssp : Bits 64) : Sem Unit := modifyRegs fun r => { r with ssp := ssp }
def setTracker (t : Tracker) : Sem Unit := do when (← regs).tracking (modifyRegs (·.withTracker t))
def storeShadow {n : Nat} (la : Bits 64) (v : Bits n) : Sem Unit := do
def waitUnlessSuppressed : Sem Unit := do
end X86.Sem
module
namespace X86.Sem
public import X86.Sem.Access
restarts, so its first and last byte may be fetched again. -/
