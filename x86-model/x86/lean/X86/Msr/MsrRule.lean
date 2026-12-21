-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
module

public import X86.Sem.Fault
public import X86.Msr.Masks

/-! How a platform MSR treats reads and writes. A bit that a rule does not mention is optional:
changing it may fault, be ignored or succeed. -/

@[expose] public section
namespace X86.Insn
open Sem

inductive MsrAccess
  | readWrite | readOnly | writeOnly
  /-- Clearing a bit always succeeds. -/
  | clearable
  /-- Read-only once bit 0 is set. -/
  | lockable
  /-- A write may fault, since firmware may lock the register. -/
  | guarded
  /-- Any access may fault, for reasons that are not modelled. -/
  | uncertain
  deriving DecidableEq

structure MsrRule where
  access : MsrAccess
  /-- Bits that accept any value. -/
  writable : Bits 64
  /-- Bits that read as anything, unless in `alwaysClear`. A write takes their old value as zero. -/
  volatile : Bits 64
  /-- Bits that fault if set. -/
  reserved : Bits 64
  /-- Bits whose change is not modelled. -/
  unmodelled : Bits 64

/-- Both ends are included. -/
structure MsrRange where
  (first last : Nat)

def MsrRange.one (index : Nat) : MsrRange := ⟨index, index⟩

/-- Register `k` of each group of `size` registers. -/
def MsrRange.each (x : MsrRange) (size k : Nat) : List MsrRange :=
  (List.range ((x.last + 1 - x.first) / size)).map fun i => .one (x.first + size * i + k)

def MsrRange.contains (x : MsrRange) (index : Nat) : Bool := x.first ≤ᵇ index && index ≤ᵇ x.last

abbrev MsrTable := List (MsrRule × List MsrRange)

/-- Both vendors have these, with different bits. -/
def specCtrl : Nat := 0x48
def predCmd : Nat := 0x49

namespace MsrRule

/-- Bits outside `defined` are reserved. -/
def control (writable defined : Bits 64) : MsrRule :=
  { access := .readWrite, writable := writable, volatile := 0#64, reserved := ~~~defined
    unmodelled := 0#64 }

def constant : MsrRule := { control everyBit everyBit with access := .readOnly }

/-- Reads as anything. A write faults or is ignored. -/
def status : MsrRule := { constant with volatile := everyBit }
