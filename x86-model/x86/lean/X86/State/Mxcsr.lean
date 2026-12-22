





















    Bits.ofFlags 32 [(6, m.denormalsAreZero), (15, m.flushToZero), (17, m.allowsMisaligned)]
    denormalsAreZero := false, flushToZero := false, allowsMisaligned := false }
    denormalsAreZero := x.bit 6, flushToZero := x.bit 15, allowsMisaligned := x.bit 17 }
    mode := RoundMode.ofBits (x.slice 13 2)
  ((switches.splice 0 m.raised.toBits).splice 7 m.masked.toBits).splice 13 m.mode.toBits
  (denormalsAreZero flushToZero : Bool)
  (raised masked : FloatExceptions)
  /-- SSE arithmetic accepts misaligned operands. APM 1 4.3.2. -/
  [FloatException.invalid, .denormal, .zeroDivide].contains e
  [invalid, denormal, zeroDivide, overflow, underflow, inexact]
  allowsMisaligned : Bool
  Bits.ofFlags 6 (FloatException.positions.map fun p => (p.2, s.get p.1))
  deriving DecidableEq
  deriving DecidableEq, Hashable
  es.foldl (fun t e => t.set e true) s
  FloatException.positions.foldl (fun s p => s.set p.1 (x.bit p.2)) (Table.const false)
  let switches :=
  mode : RoundMode
  { m with raised := m.raised.adding es }
  { raised := FloatExceptions.ofBits (x.slice 0 6), masked := FloatExceptions.ofBits (x.slice 7 6)
  { raised := Table.const false, masked := Table.const true, mode := .nearest
  | .down => 1#2
  | .nearest => 0#2
  | .towardZero => 3#2
  | .up => 2#2
  | invalid | denormal | zeroDivide | overflow | underflow | inexact
-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-! MXCSR controls vector floating point. An exception sets a sticky flag; it also faults unless
/-- Each exception with its bit position. -/
/-- Raised by the operands, before anything is rounded. -/
/-- The value after reset: everything masked, round to nearest. -/
/-- What bfloat16 instructions use in place of MXCSR. -/
@[expose] public section
abbrev FloatException.all : List FloatException :=
abbrev FloatExceptions := Table FloatException Bool
def FloatException.isEarly (e : FloatException) : Bool :=
def FloatException.positions : List (FloatException × Nat) := all.zipIdx
def FloatExceptions.adding (s : FloatExceptions) (es : List FloatException) : FloatExceptions :=
def FloatExceptions.ofBits (x : Bits 6) : FloatExceptions :=
def FloatExceptions.toBits (s : FloatExceptions) : Bits 6 :=
def Mxcsr.allMasked (m : Mxcsr) : Mxcsr := { m with masked := Table.const true }
def Mxcsr.flagging (m : Mxcsr) (es : List FloatException) : Mxcsr :=
def Mxcsr.flushing : Mxcsr := { Mxcsr.initial with denormalsAreZero := true, flushToZero := true }
def Mxcsr.initial : Mxcsr :=
def Mxcsr.ofBits (x : Bits 32) : Mxcsr :=
def Mxcsr.toBits (m : Mxcsr) : Bits 32 :=
def RoundMode.ofBits (x : Bits 2) : RoundMode := [nearest, down, up].getD x.toNat towardZero
def RoundMode.toBits : RoundMode → Bits 2
end X86
inductive FloatException
inductive RoundMode | nearest | down | up | towardZero
it is masked. SDM 1 10.2.3, APM 1 4.2.2. -/
module
namespace X86
public import X86.Base.Bits
public import X86.Base.Table
structure Mxcsr where
