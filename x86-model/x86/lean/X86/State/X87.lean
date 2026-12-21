-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
module

public import X86.State.Mxcsr

/-! The x87 unit: eight 80-bit registers used as a stack. MMX uses their low 64 bits. SDM 1 8.1 and
9.2, APM 1 6.2. -/

@[expose] public section
namespace X86

structure X87Control where
  masked : FloatExceptions
  /-- Selects the significand width that results are rounded to. -/
  precision : Bits 2
  mode : RoundMode
  /-- Stored, with no effect. -/
  infinity : Bool

structure X87Status where
  raised : FloatExceptions
  stackFault : Bool
  (c0 c1 c2 c3 : Bool)
  /-- The register at the top of the stack. -/
  top : Bits 3

structure X87 where
  /-- By physical number, not stack position. -/
  reg : Table (Bits 3) (Bits 80)
  inUse : Table (Bits 3) Bool
  control : X87Control
  status : X87Status
  lastOpcode : Bits 11
  (lastIp lastData : Bits 64)
  (lastCs lastDs : Bits 16)

def X87Control.toBits (c : X87Control) : Bits 16 :=
  let switches := Bits.ofFlags 16 [(6, true), (12, c.infinity)]
  ((switches.splice 0 c.masked.toBits).splice 8 c.precision).splice 10 c.mode.toBits

def X87Control.ofBits (x : Bits 16) : X87Control :=
  { masked := FloatExceptions.ofBits (x.slice 0 6), precision := x.slice 8 2
    mode := RoundMode.ofBits (x.slice 10 2), infinity := x.bit 12 }

def X87Status.ofBits (x : Bits 16) : X87Status :=
  { raised := FloatExceptions.ofBits (x.slice 0 6), stackFault := x.bit 6
    c0 := x.bit 8, c1 := x.bit 9, c2 := x.bit 10, c3 := x.bit 14, top := x.slice 11 3 }

/-- An unmasked exception waits to be reported. -/
def X87.pending (f : X87) : Bool := f.status.raised.toBits &&& ~~~f.control.masked.toBits != 0#6

def X87.statusWord (f : X87) : Bits 16 :=
  let s := f.status
