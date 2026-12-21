-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
module

public import X86.Config.Vmx

/-! What a VMX exit reports, and the numbers of exit reasons. SDM 3C 27, 3D Appendix C. -/

@[expose] public section
namespace X86

/-- What an exit reports. `none` is a value the manual leaves open. -/
structure VmxExit where
  code : Nat
  (qualification linear : Option (Bits 64))
  /-- The event that exits, with its error code in the upper half. -/
  event : Option (Bits 64)
  nextRip : Option (Bits 64)
  /-- Fields that get another value than the usual one. -/
  details : VmcsFields

def VmxExit.plain (code : Nat) : VmxExit := ⟨code, none, none, none, none, []⟩

def VmxExit.qualified (code : Nat) (info : Bits 64) : VmxExit :=
  { plain code with qualification := some info }

namespace VmxExit
def exception : Nat := 0
def interrupt : Nat := 1
def tripleFault : Nat := 2
def init : Nat := 3
def sipi : Nat := 4
def interruptWindow : Nat := 7
def nmiWindow : Nat := 8
def taskSwitch : Nat := 9
def cpuid : Nat := 10
def getsec : Nat := 11
def hlt : Nat := 12
def invd : Nat := 13
def invlpg : Nat := 14
def rdpmc : Nat := 15
def rdtsc : Nat := 16
def vmcall : Nat := 18
def vmclear : Nat := 19
def vmlaunch : Nat := 20
def vmptrld : Nat := 21
def vmptrst : Nat := 22
def vmread : Nat := 23
def vmresume : Nat := 24
def vmwrite : Nat := 25
def vmxoff : Nat := 26
