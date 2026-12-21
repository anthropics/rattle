-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
module

public import X86.Base.Bits

/-! What an SVM exit reports, and the exit codes, which also number the intercepts.
APM 2 15.6, 15.7 and Appendix C. -/

@[expose] public section
namespace X86

/-- What an exit reports. `none` is a value the manual leaves open, or no next instruction. -/
structure SvmExit where
  code : Nat
  (info1 info2 nextRip : Option (Bits 64))
  /-- The bytes at the guest's instruction pointer. -/
  bytes : List Byte

def SvmExit.plain (code : Nat) : SvmExit := ⟨code, none, none, none, []⟩

namespace SvmExit
def crRead (cr : Nat) : Nat := cr
def crWrite (cr : Nat) : Nat := 0x10 + cr
def drRead (dr : Nat) : Nat := 0x20 + dr
def drWrite (dr : Nat) : Nat := 0x30 + dr
def exception (vector : Bits 8) : Nat := 0x40 + vector.toNat
def intr : Nat := 0x60
def nmi : Nat := 0x61
def smi : Nat := 0x62
def init : Nat := 0x63
def vintr : Nat := 0x64
def cr0Selective : Nat := 0x65
def idtrRead : Nat := 0x66
def gdtrRead : Nat := 0x67
def ldtrRead : Nat := 0x68
def trRead : Nat := 0x69
def idtrWrite : Nat := 0x6A
def gdtrWrite : Nat := 0x6B
def ldtrWrite : Nat := 0x6C
def trWrite : Nat := 0x6D
def rdtsc : Nat := 0x6E
def rdpmc : Nat := 0x6F
def pushf : Nat := 0x70
