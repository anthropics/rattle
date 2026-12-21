-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import X86.Chip.Claim
import X86Run.Boot.Vmcs

/-! The processors and memory: the configuration of the machine. -/
namespace X86.Boot
open Insn

structure Board where
  vendor : Vendor
  /-- One fewer than the number of processors. -/
  others : Nat
  megabytes : Nat

/-- The rate of the time-stamp counter and of the APIC timer. -/
def hertz : Nat := 100000000

/-- The page of the reset address. -/
def romPage : Nat := 0xFFFFF

def chip : Vendor → Chip
  | .intel => .sapphireRapids
  | .amd => .zen4

/-- Intel's BIOS_SIGN_ID may read as anything. Linux 7.0 takes this revision as current. -/
def microcode : Nat := 0x2C0003F7 <<< 32

def shared : List Feature :=
  Feature.basic ++ Feature.recent ++ Feature.avx512Base ++
  [.pse36, .sep, .nx, .page1gb, .pcid, .invpcid, .smep, .smap, .umip, .pku, .cetSs, .fsgsbase,
   .x2apic, .rdtscp, .rdpid, .rdrand, .rdseed, .xsave, .xsaveopt, .xsavec, .xgetbvInUse, .xsaves,
   .clflushopt, .clwb, .bmi2, .adx, .aes, .sha, .gfni, .pclmulqdq, .avx, .avx2, .fma, .f16c, .vaes,
   .vpclmulqdq, .avx512ifma, .avx512vbmi, .avx512vbmi2, .avx512vnni, .avx512bitalg,
   .avx512vpopcntdq, .avx512bf16]

def features (vendor : Vendor) : List Feature :=
  shared ++ vendor.chipFeatures ++ match vendor with
  | .intel => [.vmx, .tscDeadline, .cetIbt, .serialize, .movdiri, .movdir64b, .avxVnni, .avx512fp16]
  | .amd =>
    [.svm, .sse4a, .altMovCr8, .noLongModeLimits, .nullSelectorClearsBase, .nestedPaging, .lbrVirt,
     .svmLock, .nrips, .tscRatio, .vmcbClean, .flushByAsid, .decodeAssists, .pauseFilter,
     .pauseThreshold, .vmsaveVirt, .vgif, .vnmi, .vmcbAddressCheck]

abbrev Leaf := (Nat × Nat) × CpuidResult

def brand (name : String) : List Leaf :=
  let word (k : Nat) := Bits.ofBytes 32 ((name.toUTF8.toList.drop (4 * k)).map (·.toBitVec))
  [0, 1, 2].map fun k =>
    ((0x80000002 + k, 0), ⟨word (4 * k), word (4 * k + 1), word (4 * k + 2), word (4 * k + 3)⟩)

/-- CPUID by leaf and subleaf, without the features. Leaves 6 and 80000007H say that the clocks
never stop, BH numbers the processors, DH lays out the save area, 15H and 16H give rates. -/
def Board.numbers (b : Board) (id : Bits 32) : List Leaf :=
  let name (last) :=
    CpuidResult.mk last b.vendor.signature (b.vendor.signatureEnd.slice 32 32)
      (b.vendor.signatureEnd.slice 0 32)
  let masks := if b.vendor == .intel then 1088 else 832
  [((1, 0), ⟨(chip b.vendor).signature, id <<< 24 ||| 0x800, 0, 0⟩), ((7, 0), ⟨1, 0, 0, 0⟩),
   ((7, 1), ⟨0, 0, 0, 0⟩), ((0x80000001, 0), ⟨0, 0, 0, 0⟩), ((0x80000008, 0), ⟨0x302E, 0, 0, 0⟩),
   ((6, 0), ⟨4, 0, 0, 0⟩), ((0x80000007, 0), ⟨0, 0, 0, 0x100⟩), ((0xB, 0), ⟨0, 1, 0x100, id⟩),
   ((0xB, 1), ⟨8, .ofNat 32 (b.others + 1), 0x201, id⟩), ((0xB, 2), ⟨0, 0, 2, id⟩),
   ((0xD, 0), ⟨0x2E7, 0, masks + 1608, 0⟩), ((0xD, 1), ⟨0, 0, 0x1800, 0⟩),
   ((0xD, 2), ⟨256, 576, 0, 0⟩), ((0xD, 5), ⟨64, masks, 0, 0⟩), ((0xD, 6), ⟨512, masks + 64, 0, 0⟩),
   ((0xD, 7), ⟨1024, masks + 576, 0, 0⟩), ((0xD, 9), ⟨8, masks + 1600, 0, 0⟩),
   ((0xD, 11), ⟨16, 0, 1, 0⟩), ((0xD, 12), ⟨24, 0, 1, 0⟩)] ++
  match b.vendor with
  | .intel =>
    [((0, 0), name 0x16), ((0x80000000, 0), ⟨0x80000008, 0, 0, 0⟩),
     ((0x15, 0), ⟨1, 1, .ofNat 32 hertz, 0⟩), ((0x16, 0), ⟨.ofNat 32 (hertz / 10 ^ 6), 0, 0, 0⟩)] ++
      brand "Lean model of Sapphire Rapids"
  | .amd =>
    [((0, 0), name 0xD), ((0x80000000, 0), name 0x80000021), ((0x8000000A, 0), ⟨1, 0x8000, 0, 0⟩),
     ((0x80000021, 0), ⟨0, 0, 0, 0⟩)] ++ brand "Lean model of Zen 4"

def Leaf.offer (x : Leaf) (f : Feature) : Leaf :=
  if x.1 != (f.leaf, f.subleaf) then x else
  (x.1, match f.reg with
    | .eax => { x.2 with eax := x.2.eax.setBit f.bit true }
    | .ebx => { x.2 with ebx := x.2.ebx.setBit f.bit true }
    | .ecx => { x.2 with ecx := x.2.ecx.setBit f.bit true }
    | .edx => { x.2 with edx := x.2.edx.setBit f.bit true })

def Board.leaves (b : Board) (id : Nat) : List Leaf :=
  (b.numbers (.ofNat 32 id)).map (features b.vendor |>.foldl Leaf.offer)

