



















     0x8000001F, 0x80000021].map (cpu.cpuid · subleaf)
    (h.cfg.cpu j).result = (h.cfg.cpu k).result
    [0, 7, 0xD, 0x12, 0x19, 0x1D, 0x1E, 0x24, 0x29, 0x80000000, 0x80000001, 0x8000000A,
    Bits.subsetOf h.xcr0.toBits (h.cfg.cpu j).userComponents)
    featureLeaves (h.cfg.cpu j) subleaf = featureLeaves (h.cfg.cpu k) subleaf
    XsaveFormat.standard.extent (h.cfg.cpu j) (h.xcr0.toBits &&& ~~~tileDataOnly) ≤ tileConfigEnd
    || (h.fixedMsr index).any fun y => y.mask.bit x.bit && y.value.bit x.bit != x.value
    ⟨0#32, Bits.ofBool 32 (cpu.reports .ptwrite), 0#32, 0#32⟩ ::
  (h.cfg.cpu j).lacksMsr index
  (h.fixedMsr index).all fun x => v.any fun w => w &&& x.mask == x.value &&& x.mask
  /-- Cores of one type give the same `ChipResult`s. -/
  /-- Five-level paging is on. -/
  /-- Linear-address-space separation may be on. -/
  /-- Locking the bus may cause a debug trap. -/
  /-- Only tile data comes after the tile configuration. -/
  /-- RDFSBASE and its relatives may be used. -/
  /-- RDTSC and RDTSCP may be used. -/
  /-- SMX, masking of kernel pointers and the guard on debug registers are off. -/
  /-- SYSCALL jumps to an address in the kernel's half, and SYSENTER to another address. -/
  /-- The bits of platform MSRs known not to change, such as the one that permits CPUID. -/
  /-- The exit from a guest leaves a larger limit. -/
  /-- The GDT lies where Linux puts it, with its descriptors for user code. False says nothing. -/
  /-- The register files that are enabled. -/
  /-- User code may run CPUID and sees every leaf. -/
  /-- XSAVE and the registers that need it, such as those of AVX, may be used. -/
  [.fpu, .cmov, .mmx, .fxsave, .sse, .sse2, .syscall, .nx, .pae]
  [cpu.modelLeaf.eax, (cpu.cpuid 0x1A 0).eax, (cpu.cpuid 0x80000026 0).ebx >>> 24]
  approximations : ∀ j k, coreType (h.cfg.cpu j) = coreType (h.cfg.cpu k) →
  Bits.ofFlags 64 [(18, h.xcr0.tiledata && !hasTiles)]
  busLockDetect : Bool
  busLockDetect : r.debug.debugCtl.bld → h.busLockDetect
  cfg : Config (lastCore + 1)
  config : h.cfg.Valid e
  cpuid : ∀ j, (.fewLeaves :: MsrSwitch.kernelOnlyCpuid).all (h.unrestricted j)
  cr0 : r.cr0 = userCr0
  features : h.Supports requiredFeatures
  fixedMsr : Bits 32 → Option FixedBits
  fsgsbase : Bool
  fsgsbase : h.fsgsbase → h.Supports [.fsgsbase]
  fsgsbase : r.cr4.fsgsbase = h.fsgsbase
  gdtr : h.linuxGdt → (isGdtBase r.gdtr.base.toNat && Bits.ule 0x37#16 r.gdtr.limit)
  homogeneous : ∀ j k subleaf,
  idtr : (r.idtr.base == Bits.ofNat 64 idtBase && Bits.ule 0xFFF#16 r.idtr.limit)
  la57 : Bool
  la57 : h.la57 → h.Supports [.la57]
  la57 : r.cr4.la57 = h.la57
  lass : Bool
  lass : h.lass → h.Supports [.lass]
  lass : r.cr4.lass → h.lass
  lastCore : Nat
  let index := Bits.ofNat 32 x.reg
  linuxGdt : Bool
  longMode : (r.efer.lme && r.efer.lma && r.efer.nxe && r.cr4.pae)
  lstar : (r.lstar.field 47 17 == 0x1FFFF && r.lstar != r.sysenter.rip)
  mask : Bits 64
  noBranchStep : r.debug.debugCtl.btf = false
  noBreakpoints : r.debug.dr7.enables = 0#8
  noCet : r.cet.user = .ofBits 0#64
  noExtensions : (r.cr4.pvi || r.cr4.kl || r.cr4.uintr || r.userMsrCtl.bit 0) = false
  noKernelSwitches : (r.cr4.smxe || r.cr4.lamSup || r.debug.dr7.gd) = false
  noOsxsave : h.osxsave = false → (h.xcr0.x87 && !h.xcr0.pkru)
  noPointerMasking : (r.cr3.lamU57 || r.cr3.lamU48 || r.efer.uaie) = false
  notGuest : r.virt.inGuest = false
  osxsave : Bool
  osxsave : h.osxsave → h.Supports [.xsave] ∧ ∀ j, (h.xcr0.consistent && h.xcr0.sse &&
  osxsave : r.cr4.osxsave = h.osxsave
  pkru : h.xcr0.pkru → h.Supports [.pku]
  rdtsc : Bool
  ring3 : r.cpl = 3#2
  saveArea : h.osxsave → ∀ j,
  sse : (r.cr4.osfxsr && r.cr4.osxmmexcpt)
  syscall : (r.efer.sce && !r.cr4.fred)
  tsd : r.cr4.tsd = !h.rdtsc
  UserMode h r ∧ hasTiles.all (r.xfd == h.xfdValue ·)
  value : Bits 64
  xcr0 : r.xcr0 = h.xcr0 ∧ r.cr4.pke = h.xcr0.pkru
  xcr0 : Xcr0
  xfd : h.xcr0.tiledata → h.Supports [.xfd] ∧ ∀ j, (h.cfg.cpu j).disableable.bit 18
  xfd : ∃ hasTiles, r.xfd = h.xfdValue hasTiles
  { cpu.modelLeaf with eax := 0#32, ebx := 0#32 } :: cpu.addressLeaf.without .wbnoinvd ::
  ∀ j, features.all (h.cfg.cpu j).has
-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-! The processors a process runs on, and how the kernel has set them up. -/
/-- `UserMode` for a thread that has tile data or not, if that is known. -/
/-- `v` may be read from the register. -/
/-- A machine whose processors are numbered up to `lastCore`. -/
/-- A table of segment descriptors (GDT) starts a later page in the 512 GiB from there. -/
/-- Protection, paging, caches, alignment checks and the floating-point unit are on. -/
/-- Switch `x` is off on processor `j`: the MSR is missing, or known to hold the other value. -/
/-- The features that every processor must have. -/
/-- The kernel's registers while user code runs. Those not named may hold anything. -/
/-- The model, and the type of core as Intel and AMD report it. -/
/-- The parts of CPUID that report the vendor, features and the layout of saved registers. Leaf 1
/-- The setup could be a real machine as Linux sets it up, with processors that look alike. -/
/-- The value of XFD: tile data (component 18) is disabled for a thread that does not have it. -/
/-- Where `mask` has a one, the register agrees with `value`. -/
/-- Where Linux has the table of interrupt gates (IDT). -/
/-- Where the tile configuration ends in an XSAVE area. -/
@[expose] public section
abbrev ThreadMode (h : UserConfig) (hasTiles : Option Bool) (r : SystemRegs) : Prop :=
abbrev tileConfigEnd : Nat := 2816
abbrev UserConfig.xfdValue (h : UserConfig) (hasTiles : Bool) : Bits 64 :=
abbrev userCr0 : Cr0 := .ofBits 0x80050033#64
and leaf 14H only for PTWRITE. -/
counts without EAX and EBX and leaf 80000008H without WBNOINVD, which may differ between processors,
def coreType (cpu : CpuModel) : List (Bits 32) :=
def featureLeaves (cpu : CpuModel) (subleaf : Nat) : List CpuidResult :=
def idtBase : Nat := 0xFFFFFE0000000000
def isGdtBase (a : Nat) : Bool := a % pageBytes == 0 && idtBase <ᵇ a && a <ᵇ idtBase + 2 ^ 39
def requiredFeatures : List Feature :=
def UserConfig.admitsMsr (h : UserConfig) (index : Bits 32) (v : Option (Bits 64)) : Bool :=
def UserConfig.Supports (h : UserConfig) (features : List Feature) : Prop :=
def UserConfig.unrestricted (h : UserConfig) (j : Fin (h.lastCore + 1)) (x : MsrSwitch) : Bool :=
end X86.User
module
namespace X86.User
open Insn
public import X86.Chip.Claim
structure FixedBits where
structure UserConfig where
structure UserConfig.Valid (h : UserConfig) (e : Evidence) : Prop where
structure UserMode (h : UserConfig) (r : SystemRegs) : Prop where
