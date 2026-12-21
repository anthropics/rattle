
























     (15, f.pending)]
    [(6, s.stackFault), (7, f.pending), (8, s.c0), (9, s.c1), (10, s.c2), (14, s.c3),
    c0 := x.bit 8, c1 := x.bit 9, c2 := x.bit 10, c3 := x.bit 14, top := x.slice 11 3 }
    control := X87Control.ofBits 0x37F#16, status := X87Status.ofBits 0#16
    lastOpcode := 0#11, lastIp := 0#64, lastData := 0#64, lastCs := 0#16, lastDs := 0#16 }
    mode := RoundMode.ofBits (x.slice 10 2), infinity := x.bit 12 }
  ((switches.splice 0 c.masked.toBits).splice 8 c.precision).splice 10 c.mode.toBits
  (c0 c1 c2 c3 : Bool)
  (lastCs lastDs : Bits 16)
  (lastIp lastData : Bits 64)
  (switches.splice 0 s.raised.toBits).splice 11 s.top
  /-- By physical number, not stack position. -/
  /-- Selects the significand width that results are rounded to. -/
  /-- Stored, with no effect. -/
  /-- The register at the top of the stack. -/
  Bits.ofLanes 8 1 fun r => Bits.ofBool 1 (f.inUse.get (Bits.ofNat 3 r))
  control : X87Control
  depth : Bits 3
  else 2#2
  else if x.bit 63 && exponent != 0#15 && exponent != Bits.allOnes 15 then 0#2
  else if x.slice 0 79 == 0#79 then 1#2
  if !f.inUse.get r then 3#2
  if f.pending then { f with control := old.control } else f
  infinity : Bool
  inUse : Table (Bits 3) Bool
  lastOpcode : Bits 11
  let exponent := x.slice 64 15
  let s := f.status
  let switches := Bits.ofFlags 16
  let switches := Bits.ofFlags 16 [(6, true), (12, c.infinity)]
  let x := f.reg.get r
  masked : FloatExceptions
  mode : RoundMode
  precision : Bits 2
  raised : FloatExceptions
  reg : Table (Bits 3) (Bits 80)
  stackFault : Bool
  status : X87Status
  stops.any fun e => f.status.raised.get e && !f.control.masked.get e
  top : Bits 3
  { f with inUse := Table.ofFn fun r => x.bit r.toNat }
  { f with inUse := Table.ofFn fun r => x.lane 2 r.toNat != 3#2 }
  { masked := FloatExceptions.ofBits (x.slice 0 6), precision := x.slice 8 2
  { raised := FloatExceptions.ofBits (x.slice 0 6), stackFault := x.bit 6
  { reg := Table.const 0#80, inUse := Table.const false
-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-! The x87 unit: eight 80-bit registers used as a stack. MMX uses their low 64 bits. SDM 1 8.1 and
/-- 0 for a normal number, 1 for zero, 2 for any other contents, 3 if empty. SDM 1 8.1.7. -/
/-- A position on the stack, counted from the top. -/
/-- An unmasked exception waits to be reported. -/
/-- Keep the old control word if an exception is pending. -/
/-- One bit per register, set if it is in use. -/
/-- One of these exceptions is raised and unmasked. -/
9.2, APM 1 6.2. -/
@[expose] public section
def st0 : StackPos := ⟨0#3⟩
def st1 : StackPos := ⟨1#3⟩
def st7 : StackPos := ⟨7#3⟩
def X87.holds (f : X87) (i : StackPos) : Bool := f.inUse.get (f.physical i)
def X87.initial : X87 :=
def X87.keepingControl (f old : X87) : X87 :=
def X87.pending (f : X87) : Bool := f.status.raised.toBits &&& ~~~f.control.masked.toBits != 0#6
def X87.physical (f : X87) (i : StackPos) : Bits 3 := f.status.top + i.depth
def X87.shortTags (f : X87) : Bits 8 :=
def X87.st (f : X87) (i : StackPos) : Bits 80 := f.reg.get (f.physical i)
def X87.statusWord (f : X87) : Bits 16 :=
def X87.stopped (f : X87) (stops : List FloatException) : Bool :=
def X87.tag (f : X87) (r : Bits 3) : Bits 2 :=
def X87.tagWord (f : X87) : Bits 16 := Bits.ofLanes 16 2 fun r => f.tag (Bits.ofNat 3 r)
def X87.withShortTags (f : X87) (x : Bits 8) : X87 :=
def X87.withTagWord (f : X87) (x : Bits 16) : X87 :=
def X87Control.ofBits (x : Bits 16) : X87Control :=
def X87Control.toBits (c : X87Control) : Bits 16 :=
def X87Status.ofBits (x : Bits 16) : X87Status :=
end X86
module
namespace X86
public import X86.State.Mxcsr
structure StackPos where
structure X87 where
structure X87Control where
structure X87Status where
