-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
module

public import X86.Config.Config

/-! The processors that the model covers, judged by their features and by what CPUID reports.
SDM 1 21.3, ISE CPUID, APM 3 Appendix E. -/

@[expose] public section
namespace X86

def CpuModel.namesVendor (c : CpuModel) : Bool :=
  c.vendorLeaf.ebx == c.vendor.signature &&
    c.vendorLeaf.ecx ++ c.vendorLeaf.edx == c.vendor.signatureEnd

/-- Among Intel's cores, only those since Haswell and the small ones since Gracemont have all of
these. -/
def Feature.recent : List Feature :=
  [.lzcnt, .sse3, .ssse3, .sse41, .sse42, .popcnt, .cmpxchg16b, .lahf, .movbe]

/-- Only AMD's cores since Zen also have these two. -/
def Vendor.recent : Vendor → List Feature
  | .intel => Feature.recent
  | .amd => .clflushopt :: .x87PointersZeroed :: Feature.recent

/-- The processor reports this feature, unless it reports a hypervisor, which may hide it. -/
def Vendor.mark : Vendor → Feature
  | .intel => .lzcnt
  | .amd => .clflushopt

def Feature.retired : List Feature :=
  [.xop, .lwp, .tbm, .amd3dNow, .avx512pf, .avx512er, .avx512x4vnniw, .avx512x4fmaps]

/-- Features that only the other vendor has. -/
def Vendor.foreign : Vendor → List Feature
  | .intel =>
    [.sse4a, .misalignedSse, .fma4, .monitorx, .clzero, .rdpru, .mcommit, .avx512Bmm, .svm,
     .svmLock, .skinit, .invlpgb, .snp, .upperAddressIgnore]
  | .amd =>
    [.hle, .rtm, .rtmAlwaysAborts, .tsxLdtrk, .sgx, .ptwrite, .waitpkg, .keyLocker, .enqcmd, .uintr,
     .amxTile, .raoInt, .userMsr, .vmx, .cetIbt]

/-- Reported by every processor. The model uses several without testing for them. -/
def Feature.basic : List Feature :=
  [.fpu, .debugExtensions, .pse, .tsc, .msr, .pae, .cmpxchg8b, .apic, .globalPages, .cmov, .pat,
   .clflush, .mmx, .fxsave, .sse, .sse2, .syscall, .longMode]

def Feature.avx512Base : List Feature := [.avx512f, .avx512cd, .avx512dq, .avx512bw, .avx512vl]

def Feature.avx512Later : List Feature :=
  [.avx512ifma, .avx512vbmi, .avx512vbmi2, .avx512vnni, .avx512bitalg, .avx512vpopcntdq,
   .avx512bf16, .avx512fp16]
