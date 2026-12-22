





























    askPlatform (.writeMsr index (← rule.accept (← rule.observe held) v))
    unmodelled := 0#64 }
  (first last : Nat)
  (List.range ((x.last + 1 - x.first) / size)).map fun i => .one (x.first + size * i + k)
  /-- A write may fault, since firmware may lock the register. -/
  /-- Any access may fault, for reasons that are not modelled. -/
  /-- Bits that accept any value. -/
  /-- Bits that fault if set. -/
  /-- Bits that read as anything, unless in `alwaysClear`. A write takes their old value as zero. -/
  /-- Bits whose change is not modelled. -/
  /-- Clearing a bit always succeeds. -/
  /-- Read-only once bit 0 is set. -/
  access : MsrAccess
  deriving DecidableEq
  disturb doubtful v
  gpIf ((v &&& rule.reserved != 0#64 && checked) || (rule.access == .lockable && old.bit 0))
  gpIf (rule.access == .writeOnly)
  gpIf (v &&& rule.reserved != 0#64)
  if rule.access == .readOnly then maybe gp else do
  let changed := v ^^^ (old &&& ~~~rule.volatile)
  let checked := !(← showsIf .commandBitsUnchecked (rule.access == .writeOnly))
  let doubtful := tried &&& ~~~rule.writable
  let tried := if rule.access == .clearable then changed &&& v else changed
  let unsettled := if held.isSome then rule.volatile else everyBit
  mayGpIf (!Bits.subsetOf v rule.writable)
  mayGpIf (doubtful != 0#64 || [.guarded, .uncertain].contains rule.access)
  mayGpIf (rule.access == .uncertain)
  pure ((← disturb unsettled (held.getD 0#64)) &&& ~~~rule.alwaysClear)
  reserved : Bits 64
  rule.observe held
  stuckUnless (changed &&& rule.unmodelled == 0#64)
  unmodelled : Bits 64
  volatile : Bits 64
  writable : Bits 64
  { access := .readWrite, writable := writable, volatile := 0#64, reserved := ~~~defined
  { control writable defined with access := .writeOnly, volatile := everyBit }
  { control writable everyBit with unmodelled := ~~~(writable ||| known) }
  { gauge 0#64 with access := .uncertain, unmodelled := active }
  { gauge writable with access := .clearable, volatile := writable }
  { rule with writable := rule.writable ||| bits }
  | clearable
  | guarded
  | lockable
  | readWrite | readOnly | writeOnly
  | uncertain
-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-! How a platform MSR treats reads and writes. A bit that a rule does not mention is optional:
/-- A counter or hint, which hardware may change. -/
/-- Bits other than the `known` ones may have effects. -/
/-- Bits outside `defined` are reserved. -/
/-- Bits that no modelled write sets. -/
/-- Both ends are included. -/
/-- Both vendors have these, with different bits. -/
/-- Faults if the register cannot hold `v`. -/
/-- Hardware may change only the writable bits. -/
/-- If the platform holds no value, the old one is unknown, so where bits are unmodelled even
/-- No effect on execution while the `active` bits are clear. -/
/-- Reads as anything. A write faults or is ignored. -/
/-- Register `k` of each group of `size` registers. -/
/-- The value kept when `v` is written over `old`. -/
/-- The value, without the faults of a read. If the platform holds none, only the bits that are
/-- What a counter counts. Some processors reserve pin control (19) and any thread (21). -/
@[expose] public section
abbrev MsrTable := List (MsrRule × List MsrRange)
always clear are known. -/
changing it may fault, be ignored or succeed. -/
def accept (rule : MsrRule) (old v : Bits 64) : Sem (Bits 64) := do
def accepting (rule : MsrRule) (bits : Bits 64) : MsrRule :=
def admit (rule : MsrRule) (v : Bits 64) : Sem Unit := do
def alwaysClear (rule : MsrRule) : Bits 64 := rule.reserved ||| (rule.volatile &&& rule.unmodelled)
def command (writable defined : Bits 64) : MsrRule :=
def constant : MsrRule := { control everyBit everyBit with access := .readOnly }
def control (writable defined : Bits 64) : MsrRule :=
def enables (writable : Bits 64) : MsrRule :=
def eventSelect : MsrRule := gauge (bitsBelow 32 &&& ~~~bitsAt [19, 21])
def gauge (writable : Bits 64) : MsrRule := { control writable everyBit with volatile := everyBit }
def inert : MsrRule := inertUnless 0#64
def inertUnless (active : Bits 64) : MsrRule :=
def MsrRange.contains (x : MsrRange) (index : Nat) : Bool := x.first ≤ᵇ index && index ≤ᵇ x.last
def MsrRange.each (x : MsrRange) (size k : Nat) : List MsrRange :=
def MsrRange.one (index : Nat) : MsrRange := ⟨index, index⟩
def observe (rule : MsrRule) (held : Option (Bits 64)) : Sem (Bits 64) := do
def partlyKnown (writable known : Bits 64) : MsrRule :=
def predCmd : Nat := 0x49
def read (rule : MsrRule) (held : Option (Bits 64)) : Sem (Bits 64) := do
def specCtrl : Nat := 0x48
def status : MsrRule := { constant with volatile := everyBit }
def write (rule : MsrRule) (index : Bits 32) (held : Option (Bits 64)) (v : Bits 64) : Sem Unit :=
end MsrRule
end X86.Insn
inductive MsrAccess
module
namespace MsrRule
namespace X86.Insn
open Sem
public import X86.Msr.Masks
public import X86.Sem.Fault
structure MsrRange where
structure MsrRule where
writing the value just read may get stuck. -/
