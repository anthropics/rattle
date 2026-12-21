






  (info1 info2 nextRip : Option (Bits 64))
  /-- The bytes at the guest's instruction pointer. -/
  bytes : List Byte
  code : Nat
-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-! What an SVM exit reports, and the exit codes, which also number the intercepts.
/-- What an exit reports. `none` is a value the manual leaves open, or no next instruction. -/
@[expose] public section
APM 2 15.6, 15.7 and Appendix C. -/
def busLock : Nat := 0xA5
def clgi : Nat := 0x85
def cpuid : Nat := 0x72
def cr0Selective : Nat := 0x65
def crRead (cr : Nat) : Nat := cr
def crWrite (cr : Nat) : Nat := 0x10 + cr
def drRead (dr : Nat) : Nat := 0x20 + dr
def drWrite (dr : Nat) : Nat := 0x30 + dr
def exception (vector : Bits 8) : Nat := 0x40 + vector.toNat
def ferrFreeze : Nat := 0x7E
def gdtrRead : Nat := 0x67
def gdtrWrite : Nat := 0x6B
def hlt : Nat := 0x78
def icebp : Nat := 0x88
def idleHlt : Nat := 0xA6
def idtrRead : Nat := 0x66
def idtrWrite : Nat := 0x6A
def incompleteIpi : Nat := 0x401
def init : Nat := 0x63
def intr : Nat := 0x60
def invalid : Nat := 2 ^ 64 - 1
def invd : Nat := 0x76
def invlpg : Nat := 0x79
def invlpga : Nat := 0x7A
def invlpgb : Nat := 0xA0
def invlpgbIllegal : Nat := 0xA1
def invpcid : Nat := 0xA2
def ioio : Nat := 0x7B
def iret : Nat := 0x74
def ldtrRead : Nat := 0x68
def ldtrWrite : Nat := 0x6C
def monitor : Nat := 0x8A
def msr : Nat := 0x7C
def mwait : Nat := 0x8B
def mwaitArmed : Nat := 0x8C
def nestedFault : Nat := 0x400
def nmi : Nat := 0x61
def noAcceleration : Nat := 0x402
def pause : Nat := 0x77
def pmlFull : Nat := 0x407
def popf : Nat := 0x71
def pushf : Nat := 0x70
def rdpmc : Nat := 0x6F
def rdpru : Nat := 0x8E
def rdtsc : Nat := 0x6E
def rdtscp : Nat := 0x87
def rsm : Nat := 0x73
def shutdown : Nat := 0x7F
def skinit : Nat := 0x86
def smi : Nat := 0x62
def stgi : Nat := 0x84
def SvmExit.plain (code : Nat) : SvmExit := ⟨code, none, none, none, []⟩
def swint : Nat := 0x75
def taskSwitch : Nat := 0x7D
def tlbsync : Nat := 0xA4
def trRead : Nat := 0x69
def trWrite : Nat := 0x6D
def vintr : Nat := 0x64
def vmload : Nat := 0x82
def vmmcall : Nat := 0x81
def vmrun : Nat := 0x80
def vmsave : Nat := 0x83
def wbinvd : Nat := 0x89
def xsetbv : Nat := 0x8D
end SvmExit
end X86
module
namespace SvmExit
namespace X86
public import X86.Base.Bits
structure SvmExit where
