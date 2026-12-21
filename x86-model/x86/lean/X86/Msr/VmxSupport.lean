-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
module

public import X86.Sem.Fault
public import X86.State.VmxControl
public import X86.Msr.Masks

/-! The MSRs that say what a processor's VMX allows. SDM 3D Appendix A. -/

@[expose] public section
namespace X86
open Insn Vmcs

/-- The bits that must be set, and those that may be. -/
structure AllowedBits where
  (required allowed : Bits 64)

def AllowedBits.ofHalves (x : Bits 64) : AllowedBits := ⟨x &&& ~~~high32, x >>> 32⟩

def AllowedBits.admits (s : AllowedBits) (checked v : Bits 64) : Bool :=
  ((s.required &&& ~~~v) ||| (v &&& ~~~s.allowed)) &&& checked == 0#64

/-- A field with default1 controls. `msr` reports them all as required, and `trueMsr` only those
that are. A.2. -/
structure Default1Field where
  (field msr trueMsr : Nat)
  default1 : Bits 64

def Default1Field.all : List Default1Field :=
  [⟨pinControls, 0x481, 0x48D, 0x16#64⟩, ⟨primaryControls, 0x482, 0x48E, 0x401E172#64⟩,
   ⟨exitControls, 0x483, 0x48F, 0x36DFF#64⟩, ⟨entryControls, 0x484, 0x490, 0x11FF#64⟩]

namespace VmxMsr
def basic : Nat := 0x480
def misc : Nat := 0x485
def cr0Fixed0 : Nat := 0x486
def cr0Fixed1 : Nat := 0x487
def cr4Fixed0 : Nat := 0x488
def cr4Fixed1 : Nat := 0x489
def secondary : Nat := 0x48B
def eptVpid : Nat := 0x48C
def functions : Nat := 0x491
def tertiary : Nat := 0x492
def secondaryExit : Nat := 0x493

/-- Each exists if the processor allows one of the controls. -/
def optional : List (Nat × List VmxControl) :=
  [(secondary, [.secondary]), (eptVpid, [.ept, .enableVpid]), (functions, [.functions]),
   (tertiary, [.tertiary]), (secondaryExit, [.secondaryExit])]

end VmxMsr

namespace VmxSupport
variable (x : VmxSupport)

def basic : Bits 64 := x.capability VmxMsr.basic
def misc : Bits 64 := x.capability VmxMsr.misc
def cr0 : AllowedBits := ⟨x.capability VmxMsr.cr0Fixed0, x.capability VmxMsr.cr0Fixed1⟩
def cr4 : AllowedBits := ⟨x.capability VmxMsr.cr4Fixed0, x.capability VmxMsr.cr4Fixed1⟩
def eptVpid : Bits 64 := x.capability VmxMsr.eptVpid

def revision : Bits 31 := x.basic.slice 0 31
def regionBytes : Nat := x.basic.field 32 13
def narrowAddresses : Bool := x.basic.bit 48
def dualMonitor : Bool := x.basic.bit 49
def memoryType : Nat := x.basic.field 50 4
def reportsStringPorts : Bool := x.basic.bit 54
def hasTrueMsrs : Bool := x.basic.bit 55
def freeErrorCodes : Bool := x.basic.bit 56
def nestedExceptions : Bool := x.basic.bit 58
