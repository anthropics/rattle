








    vdsoSymbol v.image y.2 == some y.1 && y.1 <ᵇ v.image.size && v.entries.lookup y.1 == some y.2
    y.2 = .getcpu ∨ y.2 = .getrandom
  (vdsoNames.lookup call).bind fun name => Elf.findSymbol image (vdsoPrefix ++ name)
  /-- Linux aligns mappings if CPUID shows this family. -/
  /-- The vDSO, if Linux maps one. -/
  /-- Without RDTSC, no clock of the vDSO is listed. -/
  clocks : h.rdtsc = false → ∀ v y, h.vdsoFile = some v → y ∈ v.entries →
  config : h.config.Valid e
  notFamily15h : ∀ j, (h.cfg.cpu j).vendor = .amd → Insn.AmdMsr.family (h.cfg.cpu j) ≠ 0x15
  pageBytes ≤ᵇ v.image.size && v.entries.all fun y =>
  settings : h.settings.valid
  settings : Settings
  vdso : h.vdsoFile.all Vdso.valid
  vdsoFile : Option Vdso
  ⟨h.settings, h.la57, h.vdsoFile, if h.osxsave then h.xcr0.toBits else 0#64, h.fsgsbase⟩
-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-! A machine that runs Linux, as the process finds it. -/
/-- The first symbol of its name gives each entry, inside the image. No two calls share one. -/
/-- The hosts of which docs/CLAIM.md speaks. -/
@[expose] public section
def Host.boot (h : Host) : Boot :=
def Vdso.valid (v : Vdso) : Bool :=
def vdsoSymbol (image : File) (call : Sysno) : Option Nat :=
end X86.User.Linux
module
namespace X86.User.Linux
public import X86User.Abi.Vdso
public import X86User.Linux.State
public import X86User.Machine.UserConfig
structure Host extends config : UserConfig where
structure Host.Valid (h : Host) (e : Evidence) : Prop where
