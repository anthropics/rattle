





















      ((extended present i).foldl (fun free j => c.packAt j free + c.componentSize j) headerEnd)
    Bits.ofFlags 64 ((List.range 63).map fun i => (i, i <ᵇ 2 || c.componentSize i != 0))
    c.packAt i
  (c.cpuid saveLeaf 0).edx ++ (c.cpuid saveLeaf 0).eax
  (c.cpuid saveLeaf 1).edx ++ (c.cpuid saveLeaf 1).ecx
  (held.map fun i => l.offset c i + c.componentSize i).foldl max headerEnd
  /-- Only the `present` components take room. -/
  Bits.ofFlags 64 ((List.range' 2 61).map fun i => (i, (c.cpuid saveLeaf i).ecx.bit 2))
  c.reportedComponents &&&
  if (c.cpuid saveLeaf i).ecx.bit 1 then (free + 63) / 64 * 64 else free
  if i <ᵇ 2 then 0 else l.extendedOffset c i
  let held := (extended set 63).filter fun i => l.holds i
  | compacted (present : Bits 64)
  | compacted _ => true
  | compacted present =>
  | compacted present => present.bit i
  | compacted present => present.setBit 63 true
  | standard
  | standard => (c.cpuid saveLeaf i).ebx.toNat
  | standard => 0#64
  | standard => false
  | standard => true
-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-! Where each state component lies in a save area. Components are numbered, and a 64-bit word
/-- Leaves out any that a hypervisor lists but gives no size. -/
/-- The bits of XCR0 that may be set. -/
/-- The length of the area up to the last of `set` that it holds. -/
/-- The members of `set` below `bound` that lie after the header. -/
/-- The second word of the header. -/
/-- The set with component 18 alone. -/
/-- Those that XFD can disable. -/
/-- Where component `i` starts if packed at or after `free`. -/
@[expose] public section
CPUID describes the rest. SDM 1 13.2 and 13.4, APM 2 11.5.3. -/
def CpuModel.componentSize (c : CpuModel) (i : Nat) : Nat := (c.cpuid saveLeaf i).eax.toNat
def CpuModel.disableable (c : CpuModel) : Bits 64 :=
def CpuModel.packAt (c : CpuModel) (i free : Nat) : Nat :=
def CpuModel.reportedComponents (c : CpuModel) : Bits 64 :=
def CpuModel.supervisorComponents (c : CpuModel) : Bits 64 :=
def CpuModel.userComponents (c : CpuModel) : Bits 64 :=
def extended (set : Bits 64) (bound : Nat) : List Nat := (List.range' 2 (bound - 2)).filter set.bit
def extendedOffset (c : CpuModel) (i : Nat) : XsaveFormat → Nat
def extent (l : XsaveFormat) (c : CpuModel) (set : Bits 64) : Nat :=
def headerEnd : Nat := 576
def headerStart : Nat := 512
def holds (i : Nat) : XsaveFormat → Bool
def isCompacted : XsaveFormat → Bool
def mxcsrStart : Nat := 24
def ofBits (x : Bits 64) : XsaveFormat := if x.msb then compacted (x.setBit 63 false) else standard
def offset (l : XsaveFormat) (c : CpuModel) (i : Nat) : Nat :=
def saveLeaf : Nat := 0xD
def tileDataOnly : Bits 64 := 1#64 <<< 18
def toBits : XsaveFormat → Bits 64
end X86
end XsaveFormat
inductive XsaveFormat
is a set of them. Components 0 and 1 share the first 512 bytes, a 64-byte header follows, and
module
namespace X86
namespace XsaveFormat
public import X86.Config.Config
