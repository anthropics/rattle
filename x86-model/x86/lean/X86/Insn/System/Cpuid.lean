











      fun i => 0x80000000 + i
    [0, 1, 2, 3, 4, 5, 6, 7, 8, 0xA, 0x19, 0x1A, 0x1B, 0x1C, 0x1E, 0x1F, 0x21, 0x22, 0x23, 0x25].map
    leaf == Feature.syscall.leaf && c.hasQuirk .syscallBitNeeds64 && !(← regs).in64BitMode
    let enabled := r.xcr0.toBits ||| r.xss
    missingLeaf leaf ecx (if limited then 2 else c.lastLeaf 0) absent
    return ((← undefinedResult .leafBeyond 32) [native.toNat, x.toNat, leaf, ecx, k, top])
    { x with ebx := Bits.ofNat 32 ((XsaveFormat.compacted enabled).extent c enabled) }
    { x with ebx := Bits.ofNat 32 (XsaveFormat.standard.extent c r.xcr0.toBits) }
    { x with ecx := x.ecx.setBit Feature.ospke.bit r.cr4.pke }
    { x with ecx := x.ecx.setBit Feature.osxsave.bit r.cr4.osxsave }
  [0, 1, 2, 3, 5, 6, 9, 0xA, 0x15, 0x16, 0x19, 0x1C] ++
  else if leaf == 0 then pure { c.vendorLeaf with eax := Bits.ofNat 32 last }
  else if leaf == Feature.aesKeyLocker.leaf && !r.cr4.kl then x.without .aesKeyLocker
  else if leaf == Feature.ospke.leaf && subleaf == Feature.ospke.subleaf then
  else if leaf == saveLeaf && subleaf == 0 && c.has .xsave then
  else if leaf == saveLeaf && subleaf == 1 && (c.reports .xsavec || c.reports .xsaves) then
  else shownLeaf leaf ecx
  else x
  if !hides then pure [] else if c.has .hypervisor then anyOf [] [[.syscall]] else pure [.syscall]
  if absent || last <ᵇ leaf then
  if leaf == Feature.osxsave.leaf then
  let absent ← if leaf == 5 then MsrSwitch.noMonitor.applies else pure false
  let c ← cpu
  let c ← cpu
  let c ← cpu
  let extended := c.lastLeaf 0 <ᵇ leaf && leaf ≤ᵇ c.lastLeaf leaf
  let here := x.2.filter fun f => f.leaf == leaf && f.subleaf == subleaf
  let hidden := (← hiddenByMode leaf) :: (← Sem.mapM (hiddenIn leaf subleaf) MsrSwitch.hidden)
  let hides :=
  let hides ← if here.any (← cpu).reports then x.1.applies else pure false
  let last := if limited then 2 else c.lastLeaf leaf
  let last ← shownLeaf top ecx
  let limited ← if extended then pure false else MsrSwitch.fewLeaves.applies
  let native := !removed && !c.has .hypervisor
  let part := fun (k : Nat) (x : Bits 32) => do
  let subleaf := subleafFor leaf ecx
  let x := c.cpuid leaf subleaf
  pure (hidden.flatten.foldl CpuidResult.without (cpuidDynamic (← cpu) (← regs) leaf subleaf))
  pure (if hides then here else [])
  pure ⟨← part 0 last.eax, ← part 1 last.ebx, ← part 2 last.ecx, ← part 3 last.edx⟩
-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-! What CPUID returns in the current state. -/
/-- A hypervisor may report SYSCALL in any mode. -/
/-- MSR switches can end the basic leaves at 2, remove leaf 5 with MONITOR, and hide features. -/
/-- The answer may depend on the last basic leaf, `top`. SDM 1 21.1.3. -/
/-- The leaves that ignore ECX, which are read at subleaf 0. SDM 1 21.3, APM 3 Appendix E. -/
/-- Three feature bits and the sizes of save areas follow the current state. -/
@[expose] public section
def cpuidDynamic (c : CpuModel) (r : Regs) (leaf subleaf : Nat) : CpuidResult :=
def cpuidLeaf (leaf ecx : Nat) : Sem CpuidResult := do
def hiddenByMode (leaf : Nat) : Sem (List Feature) := do
def hiddenIn (leaf subleaf : Nat) (x : MsrSwitch × List Feature) : Sem (List Feature) := do
def missingLeaf (leaf ecx top : Nat) (removed : Bool) : Sem CpuidResult := do
def shownLeaf (leaf ecx : Nat) : Sem CpuidResult := do
def subleafFor (leaf ecx : Nat) : Nat := if wholeLeaves.contains leaf then 0 else ecx
def wholeLeaves : List Nat :=
end X86.Insn
module
namespace X86.Insn
open Sem
public import X86.Msr.MsrSwitch
public import X86.Msr.XsaveOffsets
