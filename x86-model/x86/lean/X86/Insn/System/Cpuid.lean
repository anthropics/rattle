-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
module

public import X86.Msr.MsrSwitch
public import X86.Msr.XsaveOffsets

/-! What CPUID returns in the current state. -/

@[expose] public section
namespace X86.Insn
open Sem

/-- The leaves that ignore ECX, which are read at subleaf 0. SDM 1 21.3, APM 3 Appendix E. -/
def wholeLeaves : List Nat :=
  [0, 1, 2, 3, 5, 6, 9, 0xA, 0x15, 0x16, 0x19, 0x1C] ++
    [0, 1, 2, 3, 4, 5, 6, 7, 8, 0xA, 0x19, 0x1A, 0x1B, 0x1C, 0x1E, 0x1F, 0x21, 0x22, 0x23, 0x25].map
      fun i => 0x80000000 + i

def subleafFor (leaf ecx : Nat) : Nat := if wholeLeaves.contains leaf then 0 else ecx

/-- Three feature bits and the sizes of save areas follow the current state. -/
def cpuidDynamic (c : CpuModel) (r : Regs) (leaf subleaf : Nat) : CpuidResult :=
  let x := c.cpuid leaf subleaf
  if leaf == Feature.osxsave.leaf then
    { x with ecx := x.ecx.setBit Feature.osxsave.bit r.cr4.osxsave }
  else if leaf == Feature.ospke.leaf && subleaf == Feature.ospke.subleaf then
    { x with ecx := x.ecx.setBit Feature.ospke.bit r.cr4.pke }
  else if leaf == Feature.aesKeyLocker.leaf && !r.cr4.kl then x.without .aesKeyLocker
  else if leaf == saveLeaf && subleaf == 0 && c.has .xsave then
    { x with ebx := Bits.ofNat 32 (XsaveFormat.standard.extent c r.xcr0.toBits) }
  else if leaf == saveLeaf && subleaf == 1 && (c.reports .xsavec || c.reports .xsaves) then
    let enabled := r.xcr0.toBits ||| r.xss
    { x with ebx := Bits.ofNat 32 ((XsaveFormat.compacted enabled).extent c enabled) }
  else x

def hiddenIn (leaf subleaf : Nat) (x : MsrSwitch × List Feature) : Sem (List Feature) := do
  let here := x.2.filter fun f => f.leaf == leaf && f.subleaf == subleaf
