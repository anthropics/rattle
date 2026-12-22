



















     .amxTile, .raoInt, .userMsr, .vmx, .cetIbt]
     .svmLock, .skinit, .invlpgb, .snp, .upperAddressIgnore]
    !(Feature.unknown ++ Feature.retired ++ c.vendor.foreign).any c.has &&
    && c.lastLeaf 0x80000000 ≤ᵇ 0x80000028
    (c.reports c.vendor.mark || c.reports .hypervisor) &&
    [.hle, .rtm, .rtmAlwaysAborts, .tsxLdtrk, .sgx, .ptwrite, .waitpkg, .keyLocker, .enqcmd, .uintr,
    [.sse4a, .misalignedSse, .fma4, .monitorx, .clzero, .rdpru, .mcommit, .avx512Bmm, .svm,
    [0xB, 0x1F, 0x80000026].all (ends fun x => x.ecx.field 8 8) &&
    [0xB, 0x1F].all (ends fun x => (x.eax ||| x.ebx).toNat)
    c.vendorLeaf.ecx ++ c.vendorLeaf.edx == c.vendor.signatureEnd
    Feature.basic.all c.reports && c.listsEnd && c.leavesKnown &&
    Feature.implied.all fun x => !x.1.any c.has || x.2.all c.has
    List Feature :=
   ([.avx10], avx512Later ++ [.vaes, .vpclmulqdq, .gfni])]
   ([.avx2, .fma, .f16c, .sm3], [.avx]), (amxProducts, [.amxTile]),
   ([.avxVnni, .avxIfma, .avxVnniInt8, .avxVnniInt16, .avxNeConvert, .sha512, .sm4], [.avx2]),
   ([.vaes], [.avx2, .aes]), ([.vpclmulqdq], [.avx, .pclmulqdq]),
   (avx512Base ++ avx512Later ++ [.avx512vp2intersect], [.avx2, .fma, .f16c] ++ avx512Base),
   .avx512bf16, .avx512fp16]
   .clflush, .mmx, .fxsave, .sse, .sse2, .syscall, .longMode]
   span 0x24 1 .ecx [0, 1] 3, span 0x24 1 .edx [] 0, span 0x29 0 .ebx [] 1,
   span 0x80000001 0 .ecx [14, 18, 19, 20, 25] 32, span 0x80000008 0 .ebx [22] 32,
   span 0x80000001 0 .edx [10, 18, 19, 21, 28] 32, span 0x80000021 0 .eax [25, 26] 32,
   span 0x80000021 0 .edx [] 0, span 0x80000025 0 .edx [] 0].flatten
   span 0xD 1 .eax [] 5, span 0x1E 1 .eax [5, 6] 9, span 0x24 1 .eax [] 0,
   span 7 0 .ebx [22] 32, span 7 0 .ecx [15, 26] 32, span 7 0 .edx [0, 6, 7, 12, 17, 21] 32,
   span 7 1 .eax [9, 13, 14, 15, 16, 24, 25, 28, 29] 32, span 7 1 .ebx [2] 4,
   span 7 1 .ecx [2, 3, 4] 6, span 7 1 .edx [0, 1, 2, 3, 6, 7, 9, 11, 12, 13, 16, 20] 25,
   span 7 2 .eax [] 0, span 7 2 .ebx [] 0, span 7 2 .ecx [] 0, span 0x19 0 .ebx [1, 3] 5,
  (low ++ List.range' next (32 - next)).map fun bit => ⟨leaf, subleaf, reg, bit⟩
  [([.xsaveopt, .xsavec, .xsaves, .avx], [.xsave]), ([.apx], [.xsave, .apxNciNddNf]),
  [.amxBf16, .amxInt8, .amxFp16, .amxComplex, .amxFp8, .amxAvx512, .amxMovrs]
  [.avx512ifma, .avx512vbmi, .avx512vbmi2, .avx512vnni, .avx512bitalg, .avx512vpopcntdq,
  [.fpu, .debugExtensions, .pse, .tsc, .msr, .pae, .cmpxchg8b, .apic, .globalPages, .cmov, .pat,
  [.lzcnt, .sse3, .ssse3, .sse41, .sse42, .popcnt, .cmpxchg16b, .lahf, .movbe]
  [.xop, .lwp, .tbm, .amd3dNow, .avx512pf, .avx512er, .avx512x4vnniw, .avx512x4fmaps]
  [4, 0x8000001D].all (ends fun x => x.eax.field 0 5) &&
  [span 1 0 .ecx [16] 32, span 1 0 .edx [10, 20, 30] 32,
  c.lastLeaf 0 ≤ᵇ 0x29 && (c.cpuid 7 0).eax.toNat ≤ᵇ 2 && (c.cpuid 0x24 0).eax.toNat ≤ᵇ 1
  c.namesVendor && c.vendor.recent.all c.has &&
  c.vendorLeaf.ebx == c.vendor.signature &&
  let ends := fun (part : CpuidResult → Nat) (leaf : Nat) => part (c.cpuid leaf 0xFF) == 0
  | .amd =>
  | .amd => .clflushopt
  | .amd => .clflushopt :: .x87PointersZeroed :: Feature.recent
  | .intel =>
  | .intel => .lzcnt
  | .intel => Feature.recent
-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-! The processors that the model covers, judged by their features and by what CPUID reports.
/-- Among Intel's cores, only those since Haswell and the small ones since Gracemont have all of
/-- Any feature on the left comes with all those on the right. SDM 1 16.2, APX 3.1.4.3. -/
/-- Features that only the other vendor has. -/
/-- No later leaf, or subleaf of leaf 7 or 24H, is reported: it could announce instructions. -/
/-- Only AMD's cores since Zen also have these two. -/
/-- Reported by every processor. The model uses several without testing for them. -/
/-- The `low` bits of a register, and all from `next` up. -/
/-- The lists of caches and of topology levels have ended by entry FFH, the highest level number.
/-- The model covers the processor: it meets all of the above. -/
/-- The processor reports this feature, unless it reports a hypervisor, which may hide it. -/
/-- The reserved bits of the registers that announce instructions, less some that AMD sets. -/
@[expose] public section
def CpuModel.covered (c : CpuModel) : Bool :=
def CpuModel.leavesKnown (c : CpuModel) : Bool :=
def CpuModel.listsEnd (c : CpuModel) : Bool :=
def CpuModel.namesVendor (c : CpuModel) : Bool :=
def Feature.amxProducts : List Feature :=
def Feature.avx512Base : List Feature := [.avx512f, .avx512cd, .avx512dq, .avx512bw, .avx512vl]
def Feature.avx512Later : List Feature :=
def Feature.basic : List Feature :=
def Feature.implied : List (List Feature × List Feature) :=
def Feature.recent : List Feature :=
def Feature.retired : List Feature :=
def Feature.span (leaf subleaf : Nat) (reg : CpuidReg) (low : List Nat) (next : Nat) :
def Feature.unknown : List Feature :=
def Vendor.foreign : Vendor → List Feature
def Vendor.mark : Vendor → Feature
def Vendor.recent : Vendor → List Feature
end X86
It has type zero, and in leaves 0BH and 1FH also EAX and EBX of zero. -/
module
namespace X86
public import X86.Config.Config
SDM 1 21.3, ISE CPUID, APM 3 Appendix E. -/
these. -/
