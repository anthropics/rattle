-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
module

public import X86.Base.Bits
public import X86.Base.Table

/-! MXCSR controls vector floating point. An exception sets a sticky flag; it also faults unless
it is masked. SDM 1 10.2.3, APM 1 4.2.2. -/

@[expose] public section
namespace X86

inductive FloatException
  | invalid | denormal | zeroDivide | overflow | underflow | inexact
  deriving DecidableEq, Hashable

abbrev FloatExceptions := Table FloatException Bool

abbrev FloatException.all : List FloatException :=
  [invalid, denormal, zeroDivide, overflow, underflow, inexact]

/-- Each exception with its bit position. -/
def FloatException.positions : List (FloatException × Nat) := all.zipIdx

def FloatExceptions.toBits (s : FloatExceptions) : Bits 6 :=
  Bits.ofFlags 6 (FloatException.positions.map fun p => (p.2, s.get p.1))

def FloatExceptions.ofBits (x : Bits 6) : FloatExceptions :=
  FloatException.positions.foldl (fun s p => s.set p.1 (x.bit p.2)) (Table.const false)

def FloatExceptions.adding (s : FloatExceptions) (es : List FloatException) : FloatExceptions :=
  es.foldl (fun t e => t.set e true) s

inductive RoundMode | nearest | down | up | towardZero
  deriving DecidableEq

def RoundMode.toBits : RoundMode → Bits 2
  | .nearest => 0#2
  | .down => 1#2
