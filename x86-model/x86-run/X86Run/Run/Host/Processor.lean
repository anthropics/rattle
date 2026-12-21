













      opmask := cpu.has .avx512f, zmmHi256 := cpu.has .avx512f, hi16Zmm := cpu.has .avx512f
      pkru := false, tilecfg := hasTiles cpu, tiledata := hasTiles cpu, apx := cpu.has .apx }
      ramPage page := page < 2 ^ 20, profile := cpu.profile .manual }
    && (!cpu.has .xsave || (x.consistent && x.sse && Bits.subsetOf x.toBits cpu.userComponents))
    && XsaveFormat.standard.extent cpu (x.toBits &&& ~~~tileDataOnly) ≤ᵇ tileConfigEnd
    (hostOf (cpuOf leaves)).Valid .manual := by
    [.rtm, .rtmAlwaysAborts, .cetSs, .pku, ⟨7, 0, .ebx, 9⟩, ⟨7, 0, .edx, 4⟩]
    cases reg <;> rfl
    else ⟨0, 0, 0, 0⟩
    exact Nat.lt_of_lt_of_le (by omega) (Nat.pow_le_pow_right (by decide) (Nat.le_max_left 32 _))
    exact ⟨fun _ => (Bool.and_true _).trans on, fun _ => enabled⟩
    exact ⟨fun _ => (Bool.and_true _).trans on.1.1.1, fun _ => on.1.2⟩
    features f := cpu.reports f || (unlisted cpu).contains f
    fun _ => ok.1.1, fun _ _ on => Bool.or_eq_true_iff.2 (.inl on), fun _ _ _ _ => rfl,
    fun _ => ok.1.2, ?_⟩, fun _ => ok.2, fun _ _ _ => rfl, fun _ _ _ => rfl, fun _ => rfl,
    fun _ _ => rfl, ?_, fun _ _ => fits, fun _ _ _ => Subsingleton.elim (α := Fin 1) ..,
    fun on => ?_, fun _ => rfl, fun on _ => (Bool.and_true _).trans on, nofun, nofun, nofun,
    fun on => ?_, fun _ _ => leb_iff.1 short⟩
    have : a / 4096 < 2 ^ 20 := of_decide_eq_true ram
    if leaf ≤ (leaves (leaf / 2 ^ 30 * 2 ^ 30) 0).eax.toNat then leaves leaf subleaf
    leaves.getD (33 * (leaf % 0x80000000) + min subleaf 32) ⟨0, 0, 0, 0⟩
    let leaves := if leaf < 0x80000000 then basic else extended
    readLeaf hidden (first + k / 33) (if k % 33 == 32 then 0xFF else k % 33)
    result f n xs := (cpu.evidence.knownResult f n xs).getD 0 }
    rw [if_neg (by split at beyond <;> omega)]
    simp only [hostOf, cpuOf, CpuModel.lastLeaf, Nat.mul_div_cancel _ (Nat.two_pow_pos 30)] at *
    { cpu _ := cpu, topology := ⟨fun _ => 0, fun _ => 0⟩, msrScope _ := none
    { x87 := true, sse := true, avx := cpu.has .avx, bndregs := false, bndcsr := false
  (Array.range (33 * count)).mapM fun k =>
  [.xfd, .amxTile].all cpu.has && cpu.disableable.bit 18 && cpu.userComponents.field 17 2 == 3
  busLockDetect := false
  cfg :=
  cpu.covered && cpu.physBits ≤ 52 && requiredFeatures.all cpu.has && cpu.saveAreaFits
  else [.bmi1]
  else if cpu.reports .avx512f then [.bmi1, .x87DataOnException, .x87NoSelectors]
  else if cpu.vendor == .amd then [.bmi1, .x87PointersZeroed]
  fixedMsr _ := none
  fsgsbase := cpu.has .fsgsbase
  have ⟨ok, enabled⟩ := Bool.and_eq_true_iff.1 ok
  have ⟨ok, fits⟩ := Bool.and_eq_true_iff.1 ok
  have ⟨ok, short⟩ := Bool.and_eq_true_iff.1 ok
  if !cpu.reports .hypervisor then []
  la57 := false
  lass := false
  lastCore := 0
  let basic ← readLeaves hidden 0
  let count := min 256 ((← readLeaf hidden first 0).eax.toNat + 1 - first)
  let cpu : CpuModel := ⟨vendor, cpuid, fun _ _ _ => 0, fun _ => true, fun _ => false, .absent⟩
  let cpuid : Leaves := fun leaf subleaf =>
  let extended ← readLeaves hidden 0x80000000
  let here := hidden.filter fun f => f.leaf == leaf && f.subleaf == subleafFor leaf subleaf
  let hidden := hiddenFeatures (amx && (← readLeaf [] 7 0).edx.bit Feature.amxTile.bit)
  let part (k) := (·.toBitVec) <$> Outside.cpuid leaf.toUInt32 subleaf.toUInt32 k
  let vendor := if (leaves 0 0).ebx == Vendor.amd.signature then Vendor.amd else .intel
  let x := (hostOf cpu).xcr0
  linuxGdt := true
  osxsave := cpu.has .xsave
  rdtsc := true
  refine ⟨⟨fun _ _ _ => id, nofun, fun _ => rfl,
  retiredFeatures ++ Feature.unknown ++ (if amx then [] else .amxTile :: Feature.amxProducts) ++
  return fun leaf subleaf =>
  return here.foldl (·.without ·) (clearApicIds ⟨← part 0, ← part 1, ← part 2, ← part 3⟩ leaf)
  simp only [Bool.and_eq_true, decide_eq_true_eq] at ok
  xcr0 :=
  { cpu with
  | 0x8000001E => { x with eax := 0, ebx := x.ebx &&& ~~~0xFF, ecx := x.ecx &&& ~~~0xFF }
  | 0xB | 0x1F | 0x80000026 => { x with edx := 0 }
  | 1 => { x with ebx := x.ebx &&& 0xFFFFFF }
  | _ => x
  · intro _ (a : Nat) ram
  · intro _ leaf subleaf reg beyond
  · rw [show (cpuOf leaves).has .xsave = true from on] at enabled
  · simp only [hostOf, hasTiles, List.all_cons, Bool.and_eq_true] at on
-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-! The processor that programs see: this one, less what the model or the kernel leaves out. -/
/-- Clears the numbers of the processor that happened to answer. -/
/-- The last two say that string instructions are fast, which they are not here. -/
/-- The leaves from `first` to the last one it reports: subleaves 0 to 31, and FFH for the rest. -/
/-- What hypervisors hide although it works. Intel's processors with AVX-512 have both x87 bits. -/
abbrev Leaves := (leaf subleaf : Nat) → CpuidResult
def clearApicIds (x : CpuidResult) : (leaf : Nat) → CpuidResult
def cpuOf (leaves : Leaves) : CpuModel :=
def hasTiles (cpu : CpuModel) : Bool :=
def hiddenFeatures (amx : Bool) : List Feature :=
def hostOf (cpu : CpuModel) : UserConfig where
def processor (amx : Bool) : BaseIO Leaves := do
def readLeaf (hidden : List Feature) (leaf subleaf : Nat) : BaseIO CpuidResult := do
def readLeaves (hidden : List Feature) (first : Nat) : BaseIO (Array CpuidResult) := do
def supported (cpu : CpuModel) : Bool :=
def unlisted (cpu : CpuModel) : List Feature :=
end X86.User.Runner
import X86Run.Run.Host.Chip
import X86Run.Run.Host.Outside
import X86User.Machine.UserConfig
namespace X86.User.Runner
open Decode Insn
theorem hostOf_valid {leaves} (ok : supported (cpuOf leaves) = true) :
