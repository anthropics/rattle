-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
module

public import X86.Chip.Claim

/-! The processors a process runs on, and how the kernel has set them up. -/

@[expose] public section
namespace X86.User
open Insn

/-- Where `mask` has a one, the register agrees with `value`. -/
structure FixedBits where
  mask : Bits 64
  value : Bits 64

/-- A machine whose processors are numbered up to `lastCore`. -/
structure UserConfig where
  lastCore : Nat
  cfg : Config (lastCore + 1)
  /-- XSAVE and the registers that need it, such as those of AVX, may be used. -/
  osxsave : Bool
  /-- RDTSC and RDTSCP may be used. -/
  rdtsc : Bool
  /-- RDFSBASE and its relatives may be used. -/
  fsgsbase : Bool
  /-- Locking the bus may cause a debug trap. -/
  busLockDetect : Bool
  /-- Five-level paging is on. -/
  la57 : Bool
  /-- Linear-address-space separation may be on. -/
  lass : Bool
  /-- The GDT lies where Linux puts it, with its descriptors for user code. False says nothing. -/
  linuxGdt : Bool
  /-- The register files that are enabled. -/
  xcr0 : Xcr0
  /-- The bits of platform MSRs known not to change, such as the one that permits CPUID. -/
  fixedMsr : Bits 32 → Option FixedBits

/-- `v` may be read from the register. -/
def UserConfig.admitsMsr (h : UserConfig) (index : Bits 32) (v : Option (Bits 64)) : Bool :=
  (h.fixedMsr index).all fun x => v.any fun w => w &&& x.mask == x.value &&& x.mask

def UserConfig.Supports (h : UserConfig) (features : List Feature) : Prop :=
  ∀ j, features.all (h.cfg.cpu j).has

/-- The features that every processor must have. -/
def requiredFeatures : List Feature :=
  [.fpu, .cmov, .mmx, .fxsave, .sse, .sse2, .syscall, .nx, .pae]

/-- The parts of CPUID that report the vendor, features and the layout of saved registers. Leaf 1
counts without EAX and EBX and leaf 80000008H without WBNOINVD, which may differ between processors,
and leaf 14H only for PTWRITE. -/
def featureLeaves (cpu : CpuModel) (subleaf : Nat) : List CpuidResult :=
  { cpu.modelLeaf with eax := 0#32, ebx := 0#32 } :: cpu.addressLeaf.without .wbnoinvd ::
    ⟨0#32, Bits.ofBool 32 (cpu.reports .ptwrite), 0#32, 0#32⟩ ::
    [0, 7, 0xD, 0x12, 0x19, 0x1D, 0x1E, 0x24, 0x29, 0x80000000, 0x80000001, 0x8000000A,
     0x8000001F, 0x80000021].map (cpu.cpuid · subleaf)

/-- The model, and the type of core as Intel and AMD report it. -/
def coreType (cpu : CpuModel) : List (Bits 32) :=
  [cpu.modelLeaf.eax, (cpu.cpuid 0x1A 0).eax, (cpu.cpuid 0x80000026 0).ebx >>> 24]

/-- Switch `x` is off on processor `j`: the MSR is missing, or known to hold the other value. -/
def UserConfig.unrestricted (h : UserConfig) (j : Fin (h.lastCore + 1)) (x : MsrSwitch) : Bool :=
  let index := Bits.ofNat 32 x.reg
  (h.cfg.cpu j).lacksMsr index
    || (h.fixedMsr index).any fun y => y.mask.bit x.bit && y.value.bit x.bit != x.value

/-- Where the tile configuration ends in an XSAVE area. -/
abbrev tileConfigEnd : Nat := 2816
