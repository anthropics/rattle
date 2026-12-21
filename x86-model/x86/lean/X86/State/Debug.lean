-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
module

public import X86.Base.Bits
public import X86.Base.Table

/-! Debug registers: four breakpoints on linear addresses or ports, and the reasons for the last
debug exception. SDM 3B 20.2 and 20.4.1, APM 2 13.1.1 and 13.1.7. -/

@[expose] public section
namespace X86

structure Dr6 where
  hits : Bits 4
  /-- Cleared when a bus lock traps. -/
  noBusLock : Bool
  /-- A guarded debug register was accessed. -/
  bd : Bool
  /-- A single step ended. -/
  bs : Bool
  /-- A task whose TSS has the T bit set was entered. -/
  bt : Bool
  /-- Cleared when the exception came inside a transaction. -/
  noTransaction : Bool

/-- Most unused bits read as one. -/
def Dr6.toBits (d : Dr6) : Bits 64 :=
  0xFFFE07F0#64 ||| Bits.zext 64 d.hits ||| Bits.ofFlags 64
    [(11, d.noBusLock), (13, d.bd), (14, d.bs), (15, d.bt), (16, d.noTransaction)]

def Dr6.ofBits (x : Bits 64) : Dr6 :=
  { hits := x.slice 0 4, noBusLock := x.bit 11, bd := x.bit 13, bs := x.bit 14, bt := x.bit 15
    noTransaction := x.bit 16 }

structure Dr7 where
  /-- Two bits for each breakpoint. -/
  enables : Bits 8
  /-- A fifth pair, which has no effect. -/
  exact : Bits 2
  /-- Breakpoints inside transactions are reported. -/
  rtm : Bool
  /-- Any access to a debug register faults. -/
  gd : Bool
  /-- A kind and a length for each breakpoint. -/
  conditions : Bits 16

def Dr7.toBits (d : Dr7) : Bits 64 :=
  let middle := Bits.ofFlags 6 [(0, true), (1, d.rtm), (3, d.gd)]
  Bits.zext 64 (d.conditions ++ middle ++ d.exact ++ d.enables)

def Dr7.ofBits (x : Bits 64) : Dr7 :=
  { enables := x.slice 0 8, exact := x.slice 8 2, rtm := x.bit 11, gd := x.bit 13
    conditions := x.slice 16 16 }

/-- The low bit of each pair holds for one task. Clear it in the first `pairs`. -/
def Dr7.clearLocal (d : Dr7) (pairs : Nat) : Dr7 :=
  .ofBits (d.toBits &&& ~~~Bits.ofFlags 64 ((List.range pairs).map (2 * ·, true)))

inductive BreakpointKind | off | code | memory | port
  deriving DecidableEq

def Dr7.kind (d : Dr7) (i : Nat) : BreakpointKind :=
