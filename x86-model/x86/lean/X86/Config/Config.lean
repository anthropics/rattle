-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
module

public import X86.Base.Address
public import X86.Config.Feature
public import X86.Config.Profile
public import X86.Config.Vmx

/-! What is fixed when the machine starts. Theorems quantify over it. A logical processor is one
hardware thread; several may share a physical core, and several cores a socket. Behaviours a theorem
may assume away are in `profile`; rules that follow the vendor are `Quirk`s.
`Chip/Claim` says which configurations describe real systems. -/

@[expose] public section
namespace X86

inductive Vendor
  | intel
  | amd
  deriving DecidableEq

/-- The first four letters of the vendor's name, as CPUID reports them. -/
def Vendor.signature : Vendor → Bits 32
  | .intel => 0x756E6547#32
  | .amd => 0x68747541#32

/-- The other eight letters of the vendor's name. -/
def Vendor.signatureEnd : Vendor → Bits 64
  | .intel => 0x6C65746E49656E69#64
  | .amd => 0x444D416369746E65#64

/-- What is fixed about one logical processor. -/
structure CpuModel where
  vendor : Vendor
  /-- What CPUID reports to 64-bit code when none of the switches in `Msr/MsrSwitch` applies.
  Absent leaves are zero. -/
  cpuid : (leaf subleaf : Nat) → CpuidResult
  /-- The processor's value for a `ChipResult`, given the operands and control bits. Where the
  manual gives a bound, an answer outside it is replaced by the exact result. -/
  result : ChipResult → (width : Nat) → (inputs : List Nat) → Bits width
  /-- Numbers that name no model-specific register here, whatever the platform stores. -/
  lacksMsr : Bits 32 → Bool
  /-- The features that work. CPUID may list fewer, as when a hypervisor hides some. -/
  features : Feature → Bool
  vmx : VmxSupport

def CpuModel.reports (c : CpuModel) (f : Feature) : Bool :=
  ((c.cpuid f.leaf f.subleaf).get f.reg).bit f.bit

def CpuModel.has (c : CpuModel) (f : Feature) : Bool := c.features f

/-- The processor with just the features it reports. Switches for the others may be refused. -/
def CpuModel.asReported (c : CpuModel) : CpuModel := { c with features := c.reports }

def CpuModel.vendorLeaf (c : CpuModel) : CpuidResult := c.cpuid 0 0
def CpuModel.modelLeaf (c : CpuModel) : CpuidResult := c.cpuid 1 0
def CpuModel.topologyLeaf (c : CpuModel) : CpuidResult := c.cpuid 0xB 0
def CpuModel.addressLeaf (c : CpuModel) : CpuidResult := c.cpuid 0x80000008 0

/-- The last leaf in the range of `leaf`. Leaves 0, 40000000H and 80000000H give the last basic,
hypervisor and extended leaf. SDM 1 21.1.3, APM 3 CPUID. -/
def CpuModel.lastLeaf (c : CpuModel) (leaf : Nat) : Nat :=
