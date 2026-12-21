-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
module

public import X86.Insn.Xsave.Fields

/-! What a processor must report about its save area. SDM 1 13.2, 13.4.3 and 13.5. -/

@[expose] public section
namespace X86
open Insn

/-- The reported size holds every field. Components 0 and 1 have no reported size. -/
def Insn.XsaveComponent.fits (c : CpuModel) (k : XsaveComponent) : Bool :=
  k.number <ᵇ 2 || (k.contents ⟨c, .long64, .b64, .standard⟩).all fun x =>
    x.offset + x.bytes ≤ᵇ c.componentSize k.number

/-- In the standard layout, component `i` ends before `j` starts. -/
def CpuModel.savedBefore (c : CpuModel) (i j : Nat) : Bool :=
