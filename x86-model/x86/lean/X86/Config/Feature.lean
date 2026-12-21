-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
module

public import X86.Base.Bits

/-! The CPUID instruction reports what a processor implements, one bit per feature. -/

@[expose] public section
namespace X86

structure CpuidResult where
  (eax ebx ecx edx : Bits 32)

inductive CpuidReg | eax | ebx | ecx | edx
  deriving DecidableEq

def CpuidResult.get (r : CpuidResult) : CpuidReg → Bits 32
  | .eax => r.eax
  | .ebx => r.ebx
  | .ecx => r.ecx
  | .edx => r.edx

/-- A feature is the CPUID bit that reports it. -/
structure Feature where
  (leaf subleaf : Nat)
  reg : CpuidReg
  bit : Nat
  deriving DecidableEq

def Feature.sse3 : Feature := ⟨1, 0, .ecx, 0⟩
def Feature.pclmulqdq : Feature := ⟨1, 0, .ecx, 1⟩
def Feature.monitor : Feature := ⟨1, 0, .ecx, 3⟩
def Feature.vmx : Feature := ⟨1, 0, .ecx, 5⟩
def Feature.smx : Feature := ⟨1, 0, .ecx, 6⟩
def Feature.speedStep : Feature := ⟨1, 0, .ecx, 7⟩
def Feature.ssse3 : Feature := ⟨1, 0, .ecx, 9⟩
def Feature.fma : Feature := ⟨1, 0, .ecx, 12⟩
def Feature.cmpxchg16b : Feature := ⟨1, 0, .ecx, 13⟩
def Feature.xtpr : Feature := ⟨1, 0, .ecx, 14⟩
def Feature.pcid : Feature := ⟨1, 0, .ecx, 17⟩
def Feature.sse41 : Feature := ⟨1, 0, .ecx, 19⟩
def Feature.sse42 : Feature := ⟨1, 0, .ecx, 20⟩
def Feature.x2apic : Feature := ⟨1, 0, .ecx, 21⟩
def Feature.movbe : Feature := ⟨1, 0, .ecx, 22⟩
def Feature.popcnt : Feature := ⟨1, 0, .ecx, 23⟩
def Feature.tscDeadline : Feature := ⟨1, 0, .ecx, 24⟩
def Feature.aes : Feature := ⟨1, 0, .ecx, 25⟩
def Feature.xsave : Feature := ⟨1, 0, .ecx, 26⟩
def Feature.osxsave : Feature := ⟨1, 0, .ecx, 27⟩
def Feature.avx : Feature := ⟨1, 0, .ecx, 28⟩
def Feature.f16c : Feature := ⟨1, 0, .ecx, 29⟩
def Feature.rdrand : Feature := ⟨1, 0, .ecx, 30⟩
def Feature.hypervisor : Feature := ⟨1, 0, .ecx, 31⟩

def Feature.fpu : Feature := ⟨1, 0, .edx, 0⟩
def Feature.debugExtensions : Feature := ⟨1, 0, .edx, 2⟩
def Feature.pse : Feature := ⟨1, 0, .edx, 3⟩
def Feature.tsc : Feature := ⟨1, 0, .edx, 4⟩
def Feature.msr : Feature := ⟨1, 0, .edx, 5⟩
def Feature.pae : Feature := ⟨1, 0, .edx, 6⟩
def Feature.cmpxchg8b : Feature := ⟨1, 0, .edx, 8⟩
def Feature.apic : Feature := ⟨1, 0, .edx, 9⟩
def Feature.sep : Feature := ⟨1, 0, .edx, 11⟩
def Feature.globalPages : Feature := ⟨1, 0, .edx, 13⟩
def Feature.cmov : Feature := ⟨1, 0, .edx, 15⟩
def Feature.pat : Feature := ⟨1, 0, .edx, 16⟩
def Feature.pse36 : Feature := ⟨1, 0, .edx, 17⟩
def Feature.clflush : Feature := ⟨1, 0, .edx, 19⟩
def Feature.mmx : Feature := ⟨1, 0, .edx, 23⟩
def Feature.fxsave : Feature := ⟨1, 0, .edx, 24⟩
def Feature.sse : Feature := ⟨1, 0, .edx, 25⟩
def Feature.sse2 : Feature := ⟨1, 0, .edx, 26⟩
def Feature.thermalMonitor : Feature := ⟨1, 0, .edx, 29⟩

def Feature.maskedWake : Feature := ⟨5, 0, .ecx, 1⟩
def Feature.monitorlessWait : Feature := ⟨5, 0, .ecx, 3⟩

def Feature.turbo : Feature := ⟨6, 0, .eax, 1⟩

def Feature.fsgsbase : Feature := ⟨7, 0, .ebx, 0⟩
def Feature.tscAdjust : Feature := ⟨7, 0, .ebx, 1⟩
def Feature.sgxPresent : Feature := ⟨7, 0, .ebx, 2⟩
def Feature.bmi1 : Feature := ⟨7, 0, .ebx, 3⟩
def Feature.hle : Feature := ⟨7, 0, .ebx, 4⟩
def Feature.avx2 : Feature := ⟨7, 0, .ebx, 5⟩
def Feature.x87DataOnException : Feature := ⟨7, 0, .ebx, 6⟩
def Feature.smep : Feature := ⟨7, 0, .ebx, 7⟩
def Feature.bmi2 : Feature := ⟨7, 0, .ebx, 8⟩
def Feature.invpcid : Feature := ⟨7, 0, .ebx, 10⟩
def Feature.rtm : Feature := ⟨7, 0, .ebx, 11⟩
def Feature.x87NoSelectors : Feature := ⟨7, 0, .ebx, 13⟩
def Feature.avx512f : Feature := ⟨7, 0, .ebx, 16⟩
def Feature.avx512dq : Feature := ⟨7, 0, .ebx, 17⟩
def Feature.rdseed : Feature := ⟨7, 0, .ebx, 18⟩
def Feature.adx : Feature := ⟨7, 0, .ebx, 19⟩
def Feature.smap : Feature := ⟨7, 0, .ebx, 20⟩
def Feature.avx512ifma : Feature := ⟨7, 0, .ebx, 21⟩
def Feature.clflushopt : Feature := ⟨7, 0, .ebx, 23⟩
def Feature.clwb : Feature := ⟨7, 0, .ebx, 24⟩
def Feature.avx512pf : Feature := ⟨7, 0, .ebx, 26⟩
def Feature.avx512er : Feature := ⟨7, 0, .ebx, 27⟩
def Feature.avx512cd : Feature := ⟨7, 0, .ebx, 28⟩
def Feature.sha : Feature := ⟨7, 0, .ebx, 29⟩
def Feature.avx512bw : Feature := ⟨7, 0, .ebx, 30⟩
def Feature.avx512vl : Feature := ⟨7, 0, .ebx, 31⟩

def Feature.avx512vbmi : Feature := ⟨7, 0, .ecx, 1⟩
def Feature.umip : Feature := ⟨7, 0, .ecx, 2⟩
def Feature.pku : Feature := ⟨7, 0, .ecx, 3⟩
def Feature.ospke : Feature := ⟨7, 0, .ecx, 4⟩
def Feature.waitpkg : Feature := ⟨7, 0, .ecx, 5⟩
def Feature.avx512vbmi2 : Feature := ⟨7, 0, .ecx, 6⟩
def Feature.cetSs : Feature := ⟨7, 0, .ecx, 7⟩
def Feature.gfni : Feature := ⟨7, 0, .ecx, 8⟩
def Feature.vaes : Feature := ⟨7, 0, .ecx, 9⟩
def Feature.vpclmulqdq : Feature := ⟨7, 0, .ecx, 10⟩
def Feature.avx512vnni : Feature := ⟨7, 0, .ecx, 11⟩
def Feature.avx512bitalg : Feature := ⟨7, 0, .ecx, 12⟩
def Feature.avx512vpopcntdq : Feature := ⟨7, 0, .ecx, 14⟩
def Feature.la57 : Feature := ⟨7, 0, .ecx, 16⟩
def Feature.rdpid : Feature := ⟨7, 0, .ecx, 22⟩
def Feature.keyLocker : Feature := ⟨7, 0, .ecx, 23⟩
def Feature.busLockDetect : Feature := ⟨7, 0, .ecx, 24⟩
def Feature.cldemote : Feature := ⟨7, 0, .ecx, 25⟩
def Feature.movdiri : Feature := ⟨7, 0, .ecx, 27⟩
def Feature.movdir64b : Feature := ⟨7, 0, .ecx, 28⟩
def Feature.enqcmd : Feature := ⟨7, 0, .ecx, 29⟩
def Feature.pks : Feature := ⟨7, 0, .ecx, 31⟩

def Feature.avx512x4vnniw : Feature := ⟨7, 0, .edx, 2⟩
def Feature.avx512x4fmaps : Feature := ⟨7, 0, .edx, 3⟩
def Feature.uintr : Feature := ⟨7, 0, .edx, 5⟩
def Feature.avx512vp2intersect : Feature := ⟨7, 0, .edx, 8⟩
def Feature.rtmAlwaysAborts : Feature := ⟨7, 0, .edx, 11⟩
def Feature.serialize : Feature := ⟨7, 0, .edx, 14⟩
def Feature.hybrid : Feature := ⟨7, 0, .edx, 15⟩
def Feature.tsxLdtrk : Feature := ⟨7, 0, .edx, 16⟩
def Feature.pconfig : Feature := ⟨7, 0, .edx, 18⟩
def Feature.cetIbt : Feature := ⟨7, 0, .edx, 20⟩
def Feature.amxBf16 : Feature := ⟨7, 0, .edx, 22⟩
def Feature.avx512fp16 : Feature := ⟨7, 0, .edx, 23⟩
def Feature.amxTile : Feature := ⟨7, 0, .edx, 24⟩
def Feature.amxInt8 : Feature := ⟨7, 0, .edx, 25⟩
def Feature.ibrs : Feature := ⟨7, 0, .edx, 26⟩
def Feature.stibp : Feature := ⟨7, 0, .edx, 27⟩
def Feature.ssbd : Feature := ⟨7, 0, .edx, 31⟩

def Feature.sha512 : Feature := ⟨7, 1, .eax, 0⟩
def Feature.sm3 : Feature := ⟨7, 1, .eax, 1⟩
def Feature.sm4 : Feature := ⟨7, 1, .eax, 2⟩
def Feature.raoInt : Feature := ⟨7, 1, .eax, 3⟩
def Feature.avxVnni : Feature := ⟨7, 1, .eax, 4⟩
def Feature.avx512bf16 : Feature := ⟨7, 1, .eax, 5⟩
def Feature.lass : Feature := ⟨7, 1, .eax, 6⟩
