








       hostIdtrBase].all (v.canonical c),
      (hostTrSelector :: Seg.all.map hostSelector).all fun f => (v.get f).field 0 3 == 0,
      [hostSysenterEsp, hostSysenterEip, hostFsBase, hostGsBase, hostTrBase, hostGdtrBase,
      pure (checked.controlRules c ++ v.msrListRules c ++ v.injectionRules c).hold⟩,
      v.get (hostSelector .cs) != 0#64, v.get hostTrSelector != 0#64]),
     [v.controlRegsValid c everyBit hostCr0 hostCr3 hostCr4,
     ⟨if sizesAreHost then invalidHost else invalidControls, pure (v.sizesAgree r)⟩,
     ⟨invalidControls, v.thresholdReached c left⟩,
     ⟨invalidHost, pure (v.hostRules c r).hold⟩,
     ⟨invalidHost, v.loadable c left VmcsRegister.loadedAtExit⟩]
    [⟨invalidControls,
   (!long, [v.get (hostSelector .ss) != 0#64, !cr4.pcide, !cr4.fred, v.fits 32 hostRip]),
   (long, [cr4.pae, v.hostRipFits r]),
   (v.has .loadHostCet && !long, [v.fits 32 hostCet, v.fits 32 hostSsp])]
   (v.has .loadHostCet && long, [v.canonical c hostSsp]),
   (v.has .loadHostEfer, [efer.lma == long, efer.lme == long]),
  [(true,
  EntryCheck.anyFailure
  let c ← cpu
  let checked := if narrow then low else v
  let cr4 := Cr4.ofBits (v.get hostCr4)
  let efer := Efer.known (v.get hostEfer)
  let long := v.has .host64
  let low := v.set secondaryExitControls (v.get secondaryExitControls &&& ~~~high32)
  let narrow ← showsIf .exitControlsNarrow !v.fits 32 secondaryExitControls
  let r ← regs
  let sizesAreHost ← showsIf .sizesAreHostState !v.sizesAgree r
  Segmentation.canonical { r with cr4 := .ofBits (v.get hostCr4) } (v.get hostRip)
  stuckUnless (v.usesOnly c (VmxControl.modelled ++ VmxControl.checkedOnly))
  v.has .host64 == r.efer.lma && (r.efer.lma || !v.has .guest64)
  whenShownIf .entryTrimsTpr (v.hasVirtualTpr c) (storePhysical (v.virtualTpr + 1) 0#24)
-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-! Checks on the host's state, and the error that a failed entry reports. SDM 3C 29.2. -/
/-- Canonical in the paging mode that an exit enters. SDM 3A 4.5.2. -/
/-- The error number of a check that fails. -/
@[expose] public section
def entryError (left : Option Vmcs) : Sem (Option Nat) := do
def hostRipFits (r : Regs) : Bool :=
def hostRules (r : Regs) : EntryRules :=
def sizesAgree (r : Regs) : Bool :=
end Vmcs
end X86
module
namespace Vmcs
namespace X86
open Insn Sem Virt VmxError
public import X86.Virt.Vmx.CheckControls
variable (v : Vmcs) (c : CpuModel)
