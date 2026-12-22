
























    [(11, d.noBusLock), (13, d.bd), (14, d.bs), (15, d.bt), (16, d.noTransaction)]
    conditions := x.slice 16 16 }
    debugCtl := .ofBits 0#64
    dr6 := { Dr6.ofBits 0#64 with noBusLock := true, noTransaction := true } }
    noTransaction := x.bit 16 }
  (List.range 4).filter fun i => d.dr7.kind i == w
  .ofBits (d.toBits &&& ~~~Bits.ofFlags 64 ((List.range pairs).map (2 * ·, true)))
  /-- A fifth pair, which has no effect. -/
  /-- A guarded debug register was accessed. -/
  /-- A kind and a length for each breakpoint. -/
  /-- A single step ended. -/
  /-- A task whose TSS has the T bit set was entered. -/
  /-- Address bits that AMD leaves out of the comparison. -/
  /-- Any access to a debug register faults. -/
  /-- Bits 3 to 63, which are kept but have no effect here. -/
  /-- Breakpoints inside transactions are reported. -/
  /-- Cleared when a bus lock traps. -/
  /-- Cleared when the exception came inside a transaction. -/
  /-- Due, but the hits are forgotten. -/
  /-- Locking the bus outside the kernel traps. -/
  /-- The last branches are recorded. -/
  /-- The trap flag steps to the next branch, not the next instruction. -/
  /-- Two bits for each breakpoint. -/
  0xFFFE07F0#64 ||| Bits.zext 64 d.hits ||| Bits.ofFlags 64
  address : Table (Bits 2) (Bits 64)
  bd : Bool
  Bits.ofFlags 4 ((List.range 4).map fun i => (i, d.kind i != .off))
  Bits.zext 64 (d.conditions ++ middle ++ d.exact ++ d.enables)
  bld : Bool
  bs : Bool
  bt : Bool
  btf : Bool
  c.stored ++ Bits.ofFlags 3 [(0, c.lbr), (1, c.btf), (2, c.bld)]
  conditions : Bits 16
  debugCtl : DebugCtl
  deriving DecidableEq
  deriving DecidableEq
  dr6 : Dr6
  dr7 : Dr7
  else .code
  else if condition.bit 0 then .memory
  else if condition.bit 1 then .port
  enables : Bits 8
  exact : Bits 2
  gd : Bool
  hits : Bits 4
  if d.enables.lane 2 i == 0#2 then .off
  lbr : Bool
  let condition := d.conditions.lane 4 i
  let middle := Bits.ofFlags 6 [(0, true), (1, d.rtm), (3, d.gd)]
  mask : Table (Bits 2) (Bits 32)
  noBusLock : Bool
  noTransaction : Bool
  rtm : Bool
  stored : Bits 61
  { address := Table.const 0#64, dr7 := .ofBits 0#64, mask := Table.const 0#32
  { c with lbr := false, btf := false }
  { enables := x.slice 0 8, exact := x.slice 8 2, rtm := x.bit 11, gd := x.bit 13
  { hits := x.slice 0 4, noBusLock := x.bit 11, bd := x.bit 13, bs := x.bit 14, bt := x.bit 15
  { lbr := x.bit 0, btf := x.bit 1, bld := x.bit 2, stored := x.slice 3 61 }
  | .matched hits => hits
  | _ => 0#4
  | matched (hits : Bits 4)
  | no | perhaps
  | unnamed
-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-! Debug registers: four breakpoints on linear addresses or ports, and the reasons for the last
/-- Most unused bits read as one. -/
/-- The debug-control MSR. -/
/-- The low bit of each pair holds for one task. Clear it in the first `pairs`. -/
/-- The watched bytes, by the two length bits. -/
/-- Whether a trap for memory or port breakpoints is due. -/
@[expose] public section
debug exception. SDM 3B 20.2 and 20.4.1, APM 2 13.1.1 and 13.1.7. -/
def Debug.initial : Debug :=
def Debug.watching (d : Debug) (w : BreakpointKind) : List Nat :=
def DebugCtl.afterDebugException (c : DebugCtl) : DebugCtl :=
def DebugCtl.ofBits (x : Bits 64) : DebugCtl :=
def DebugCtl.toBits (c : DebugCtl) : Bits 64 :=
def Dr6.ofBits (x : Bits 64) : Dr6 :=
def Dr6.toBits (d : Dr6) : Bits 64 :=
def Dr7.clearLocal (d : Dr7) (pairs : Nat) : Dr7 :=
def Dr7.enabled (d : Dr7) : Bits 4 :=
def Dr7.kind (d : Dr7) (i : Nat) : BreakpointKind :=
def Dr7.length (d : Dr7) (i : Nat) : Nat := [1, 2, 8, 4].getD (d.conditions.field (4 * i + 2) 2) 1
def Dr7.ofBits (x : Bits 64) : Dr7 :=
def Dr7.toBits (d : Dr7) : Bits 64 :=
def Dr7.watchesReads (d : Dr7) (i : Nat) : Bool := d.conditions.bit (4 * i + 1)
def PendingBreakpoint.hits : PendingBreakpoint → Bits 4
end X86
inductive BreakpointKind | off | code | memory | port
inductive PendingBreakpoint
module
namespace X86
public import X86.Base.Bits
public import X86.Base.Table
structure Debug where
structure DebugCtl where
structure Dr6 where
structure Dr7 where
