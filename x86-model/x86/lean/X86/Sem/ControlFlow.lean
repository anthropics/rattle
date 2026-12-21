-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
module

public import X86.Sem.Access

/-! What calls, returns and indirect jumps do when control-flow enforcement is on. -/

@[expose] public section
namespace X86.Sem

def setTracker (t : Tracker) : Sem Unit := do when (← regs).tracking (modifyRegs (·.withTracker t))

def waitUnlessSuppressed : Sem Unit := do
  when ((← regs).cetControl.tracker != .suppressed) (setTracker .waiting)

/-- Whether the legacy map marks the page of this instruction. SDM 1 18.3.6. -/
def onLegacyPage : Sem Bool := do
  let r ← startRegs
  let page := Bits.field (Segmentation.instructionStart r) 12 (r.cr4.linearBits - 12)
  let width := r.systemWidth
  let la := width.wrap ((r.cetControl.legacyMap ++ 0#12) + Bits.ofNat 64 (page / 8))
  let explicit := Privilege.supervisor r.systemFlags.ac
  let kernel := if ← shows .legacyMapIgnoresAc then .implicit else explicit
  let privilege := if r.inUserMode then .user else kernel
  let loc ← locateLinear r la 1 ⟨.read, privilege, width⟩ gp
  pure ((← load 8 loc).bit (page % 8))

/-- For an instruction that is not ENDBR. On a legacy page the wait ends and the instruction
restarts, so its first and last byte may be fetched again. -/
def checkEndbranch : Sem Unit := do
  let r ← startRegs
  when r.awaitsEndbranch do
    let admitted ← if r.cetControl.legIwEn then onLegacyPage else pure false
    raiseIf (!admitted) (.controlProtection .endbranch)
    persist (·.withTracker (if r.cetControl.suppressDis then .idle else .suppressed))
