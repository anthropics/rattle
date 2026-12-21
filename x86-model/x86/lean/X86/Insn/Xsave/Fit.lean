







      ((XsaveFormat.compacted every).extent c every) <ᵇ 2 ^ 16 &&
    (List.range' 2 61).all fun i => c.componentSize i <ᵇ 2 ^ 16
    c.savedApart (XsaveFormat.extended user 63) &&
    max (XsaveFormat.standard.extent c user)
    numbers.all fun j => i == j || c.savedBefore i j || c.savedBefore j i
    x.offset + x.bytes ≤ᵇ c.componentSize k.number
  (XsaveComponent.among every).all (XsaveComponent.fits c) &&
  k.number <ᵇ 2 || (k.contents ⟨c, .long64, .b64, .standard⟩).all fun x =>
  let every := user ||| c.supervisorComponents
  let user := c.userComponents
  numbers.all fun i => headerEnd ≤ᵇ XsaveFormat.standard.offset c i &&
  XsaveFormat.standard.offset c i + c.componentSize i ≤ᵇ XsaveFormat.standard.offset c j
-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-! What a processor must report about its save area. SDM 1 13.2, 13.4.3 and 13.5. -/
/-- Every component fits, the user components lie apart (the others have no standard place), and
/-- In the standard layout, component `i` ends before `j` starts. -/
/-- The reported size holds every field. Components 0 and 1 have no reported size. -/
/-- The standard places follow the header and do not overlap. -/
@[expose] public section
def CpuModel.saveAreaFits (c : CpuModel) : Bool :=
def CpuModel.savedApart (c : CpuModel) (numbers : List Nat) : Bool :=
def CpuModel.savedBefore (c : CpuModel) (i j : Nat) : Bool :=
def Insn.XsaveComponent.fits (c : CpuModel) (k : XsaveComponent) : Bool :=
end X86
module
namespace X86
no component or layout reaches 64 KiB. -/
open Insn
public import X86.Insn.Xsave.Fields
