








      apx := false }
      lacksMsr _ := true, features _ := false, vmx := .absent }
      ramPage page := page <ᵇ 2 ^ 40, profile := (plainCpu e 0).profile e }
      result f n x := (e.knownResult f n x).getD 0#n
      zmmHi256 := false, hi16Zmm := false, pkru := false, tilecfg := false, tiledata := false
    else if subleaf == 2 then ⟨256#32, 576#32, 0#32, 0#32⟩ else ⟨0#32, 0#32, 0#32, 0#32⟩
    if subleaf == 0 then ⟨7#32, 832#32, 832#32, 0#32⟩
    let features := if v == .amd then 0x800128#32 else 0x802168#32
    { cpu j := plainCpu e j.val, topology := ⟨(·.val), fun _ => 0⟩, msrScope _ := none
    { vendor := plainVendor e, cpuid := plainLeaves e id
    { x87 := true, sse := true, avx := true, bndregs := false, bndcsr := false, opmask := false
    ⟨0#32, 0#32, if v == .amd then 0xA1#32 else 0x21#32, 0x20100800#32⟩
    ⟨0#32, if subleaf == 0 then features else 0#32, 0#32, 0#32⟩
  .asReported
  busLockDetect := false
  cfg :=
  else if leaf == 0x80000000 then ⟨0x80000008#32, 0#32, 0#32, 0#32⟩
  else if leaf == 0x80000001 then
  else if leaf == 0x80000008 then ⟨0x3034#32, if v == .amd then 4#32 else 0#32, 0#32, 0#32⟩
  else if leaf == 0xB then ⟨0#32, if subleaf == 0 then 1#32 else 0#32, 0#32, Bits.ofNat 32 id⟩
  else if leaf == 0xD then
  else if leaf == 1 then ⟨plainModel e, 0#32, 0x34D83201#32, 0x789A37D#32⟩
  else if leaf == 7 then
  else ⟨0#32, 0#32, 0#32, 0#32⟩
  fixedMsr _ := none
  fsgsbase := false
  if leaf == 0 then ⟨0xD#32, v.signature, v.signatureEnd.slice 32 32, v.signatureEnd.slice 0 32⟩
  la57 := false
  lass := false
  lastCore := lastCore
  let v := plainVendor e
  linuxGdt := true
  osxsave := true
  rdtsc := true
  settings := .usual lastCore
  vdsoFile := none
  xcr0 :=
  | .manual => .intel
  | .manual => 0#32
  | .measured family => family.signature
  | .measured family => if Vendor.amd.chips.contains family then .amd else .intel
-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-! Processors with the features of x86-64-v3, numbered by the topology leaf. -/
@[expose] public section
def plainCpu (e : Evidence) (id : Nat) : CpuModel :=
def plainHost (lastCore : Nat) (e : Evidence) : Linux.Host where
def plainLeaves (e : Evidence) (id leaf subleaf : Nat) : CpuidResult :=
def plainModel : Evidence → Bits 32
def plainVendor : Evidence → Vendor
end X86.User
module
namespace X86.User
public import X86User.Linux.Host
