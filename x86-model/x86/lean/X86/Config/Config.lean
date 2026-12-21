

























  ((c.cpuid f.leaf f.subleaf).get f.reg).bit f.bit
  (c.cpuid (leaf / 2 ^ 30 * 2 ^ 30) 0).eax.toNat
  /-- In a valid configuration it admits whatever any processor may do. -/
  /-- Numbers that name no model-specific register here, whatever the platform stores. -/
  /-- The features that work. CPUID may list fewer, as when a hypervisor hides some. -/
  /-- The page numbers of ordinary cached memory, which keeps what is stored. That excludes holes,
  /-- The processor's value for a `ChipResult`, given the operands and control bits. Where the
  /-- What CPUID reports to 64-bit code when none of the switches in `Msr/MsrSwitch` applies.
  /-- Which registers outside `Regs` the platform holds, and who shares each. One not held has no
  Absent leaves are zero. -/
  addresses whose key ID is not zero, and memory written through them. Pages that software maps
  Bits.sext 64 (la.slice 0 c.linearBits)
  core : Fin n → Nat
  cpu : Fin n → CpuModel
  cpuid : (leaf subleaf : Nat) → CpuidResult
  deriving DecidableEq
  features : Feature → Bool
  fixed value. -/
  if c.has .avx10 then max ((c.cpuid 0x24 0).ebx.field 0 8) (if c.has .avx10v2 then 2 else 0) else 0
  if c.topologyLeaf.ebx.field 0 16 == 0 then c.modelLeaf.ebx >>> 24 else c.topologyLeaf.edx
  lacksMsr : Bits 32 → Bool
  let reported := c.addressLeaf.eax.field 0 8
  manual gives a bound, an answer outside it is replaced by the exact result. -/
  max 32 (if reported == 0 && c.has .pae then 36 else reported)
  msrScope : Bits 32 → Option MsrScope
  profile : Profile
  ramPage : Nat → Bool
  result : ChipResult → (width : Nat) → (inputs : List Nat) → Bits width
  ROM, the APIC's page, ranges kept for enclaves, trust domains or system management mode,
  socket : (core : Nat) → Nat
  topology : Topology n
  vendor : Vendor
  vmx : VmxSupport
  with another type at any time may be left out, for the whole run. -/
  | .amd => 0x444D416369746E65#64
  | .amd => 0x68747541#32
  | .intel => 0x6C65746E49656E69#64
  | .intel => 0x756E6547#32
  | amd
  | core
  | intel
  | processor
  | socket
-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-! What is fixed when the machine starts. Theorems quantify over it. A logical processor is one
/-- AVX10 after version 2, whose encodings are not known. -/
/-- Repeat the top bit of the widest linear address. -/
/-- The address bits that AMD's memory encryption leaves alone. APM 2 7.10.1. -/
/-- The address fits the widest paging mode. SDM 3A 4.5, APM 2 1.1.3. -/
/-- The address other processors send interrupts to. If the topology leaf counts no processors,
/-- The core of each of `n` logical processors, and the socket of each core, numbered
/-- The first four letters of the vendor's name, as CPUID reports them. -/
/-- The last leaf in the range of `leaf`. Leaves 0, 40000000H and 80000000H give the last basic,
/-- The other eight letters of the vendor's name. -/
/-- The processor with just the features it reports. Switches for the others may be refused. -/
/-- The width of linear addresses in the widest paging mode, active or not. -/
/-- The width of physical addresses. If none is reported, 36 with PAE or else 32. SDM 3A 5.1.4. -/
/-- What is fixed about one logical processor. -/
/-- Which processors share a model-specific register. -/
/-- Zero without AVX10. New instructions start at version 2, which may be hidden. SDM 1 16.2. -/
@[expose] public section
`Chip/Claim` says which configurations describe real systems. -/
def Config.isRam {n : Nat} (cfg : Config n) (a : PAddr) : Bool := cfg.ramPage (a / pageBytes)
def CpuModel.addressLeaf (c : CpuModel) : CpuidResult := c.cpuid 0x80000008 0
def CpuModel.apicId (c : CpuModel) : Bits 32 :=
def CpuModel.asReported (c : CpuModel) : CpuModel := { c with features := c.reports }
def CpuModel.avx10Version (c : CpuModel) : Nat :=
def CpuModel.canonical (c : CpuModel) (la : Bits 64) : Bool := canonicalAt c.linearBits la
def CpuModel.encryptionBit (c : CpuModel) : Nat := (c.cpuid 0x8000001F 0).ebx.field 0 6
def CpuModel.has (c : CpuModel) (f : Feature) : Bool := c.features f
def CpuModel.hasLaterAvx10 (c : CpuModel) : Bool := 2 <ᵇ c.avx10Version
def CpuModel.lastLeaf (c : CpuModel) (leaf : Nat) : Nat :=
def CpuModel.linearBits (c : CpuModel) : Nat := if c.has .la57 then 57 else 48
def CpuModel.modelLeaf (c : CpuModel) : CpuidResult := c.cpuid 1 0
def CpuModel.physBits (c : CpuModel) : Nat :=
def CpuModel.plainBits (c : CpuModel) : Nat := c.physBits - (c.cpuid 0x8000001F 0).ebx.field 6 6
def CpuModel.reports (c : CpuModel) (f : Feature) : Bool :=
def CpuModel.signExtend (c : CpuModel) (la : Bits 64) : Bits 64 :=
def CpuModel.topologyLeaf (c : CpuModel) : CpuidResult := c.cpuid 0xB 0
def CpuModel.vendorLeaf (c : CpuModel) : CpuidResult := c.cpuid 0 0
def Vendor.signature : Vendor → Bits 32
def Vendor.signatureEnd : Vendor → Bits 64
end X86
hardware thread; several may share a physical core, and several cores a socket. Behaviours a theorem
hypervisor and extended leaf. SDM 1 21.1.3, APM 3 CPUID. -/
inductive MsrScope
inductive Vendor
leaf 1 gives it in 8 bits. SDM 3A 13.12.8, APM 3 E.3.2. -/
may assume away are in `profile`; rules that follow the vendor are `Quirk`s.
module
namespace X86
public import X86.Base.Address
public import X86.Config.Feature
public import X86.Config.Profile
public import X86.Config.Vmx
structure Config (n : Nat) where
structure CpuModel where
structure Topology (n : Nat) where
system-wide. It decides who shares a register, whatever CPUID tells a virtual machine. -/
