-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
module

public import X86.Virt.Vmx.CheckControls

/-! Checks on the host's state, and the error that a failed entry reports. SDM 3C 29.2. -/

@[expose] public section
namespace X86
open Insn Sem Virt VmxError

namespace Vmcs
variable (v : Vmcs) (c : CpuModel)

/-- Canonical in the paging mode that an exit enters. SDM 3A 4.5.2. -/
def hostRipFits (r : Regs) : Bool :=
  Segmentation.canonical { r with cr4 := .ofBits (v.get hostCr4) } (v.get hostRip)

def hostRules (r : Regs) : EntryRules :=
  let long := v.has .host64
  let cr4 := Cr4.ofBits (v.get hostCr4)
  let efer := Efer.known (v.get hostEfer)
  [(true,
     [v.controlRegsValid c everyBit hostCr0 hostCr3 hostCr4,
      [hostSysenterEsp, hostSysenterEip, hostFsBase, hostGsBase, hostTrBase, hostGdtrBase,
       hostIdtrBase].all (v.canonical c),
      (hostTrSelector :: Seg.all.map hostSelector).all fun f => (v.get f).field 0 3 == 0,
      v.get (hostSelector .cs) != 0#64, v.get hostTrSelector != 0#64]),
