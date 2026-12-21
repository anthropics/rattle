-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
module

public import X86.Config.Config

/-! Where each state component lies in a save area. Components are numbered, and a 64-bit word
is a set of them. Components 0 and 1 share the first 512 bytes, a 64-byte header follows, and
CPUID describes the rest. SDM 1 13.2 and 13.4, APM 2 11.5.3. -/

@[expose] public section
namespace X86

def saveLeaf : Nat := 0xD
def mxcsrStart : Nat := 24
def headerStart : Nat := 512
def headerEnd : Nat := 576

def CpuModel.componentSize (c : CpuModel) (i : Nat) : Nat := (c.cpuid saveLeaf i).eax.toNat

/-- The bits of XCR0 that may be set. -/
def CpuModel.reportedComponents (c : CpuModel) : Bits 64 :=
  (c.cpuid saveLeaf 0).edx ++ (c.cpuid saveLeaf 0).eax

/-- Leaves out any that a hypervisor lists but gives no size. -/
def CpuModel.userComponents (c : CpuModel) : Bits 64 :=
  c.reportedComponents &&&
    Bits.ofFlags 64 ((List.range 63).map fun i => (i, i <ᵇ 2 || c.componentSize i != 0))

def CpuModel.supervisorComponents (c : CpuModel) : Bits 64 :=
  (c.cpuid saveLeaf 1).edx ++ (c.cpuid saveLeaf 1).ecx

/-- Those that XFD can disable. -/
def CpuModel.disableable (c : CpuModel) : Bits 64 :=
  Bits.ofFlags 64 ((List.range' 2 61).map fun i => (i, (c.cpuid saveLeaf i).ecx.bit 2))

/-- The set with component 18 alone. -/
def tileDataOnly : Bits 64 := 1#64 <<< 18

/-- Where component `i` starts if packed at or after `free`. -/
def CpuModel.packAt (c : CpuModel) (i free : Nat) : Nat :=
  if (c.cpuid saveLeaf i).ecx.bit 1 then (free + 63) / 64 * 64 else free
