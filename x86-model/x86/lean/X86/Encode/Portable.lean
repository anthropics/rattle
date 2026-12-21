













             result := fun _ n _ => 0#n, lacksMsr := fun _ => true, features := features.contains,
             vmx := .absent }
    f.valid d || ((lastingForms i).filterMap (Form.bytes least d)).contains bytes
    mode := m, apxEnabled := false, allSegments := false }
    { base with cpu.vendor := v, allSegments := allSegments }
  (f.bytes least base).filter fun bytes => (variations base).all fun d =>
  [Vendor.intel, .amd].flatMap fun v => [false, true].map fun allSegments =>
  apx : base.apxEnabled = true → d.apxEnabled = true
  avx10 : base.cpu.avx10Version ≤ d.cpu.avx10Version
  best (portableBytes base i 0) (lastingForms i)
  codeSize : d.mode.codeSize = base.mode.codeSize
  everyWidth (portableBytes base i) (lastingForms i)
  features : ∀ f, base.cpu.has f = true → d.cpu.has f = true
  vex : base.mode.hasVex = true → d.mode.hasVex = true
  { cpu := { vendor := .intel, cpuid := fun _ _ => ⟨0#32, 0#32, 0#32, 0#32⟩,
  | .fails _ => false
  | _ => true
-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-! Bytes that decode alike on every processor with at least the features of a given one. -/
/-- `d` can do all that `base` can, with the same code size. Vendor and segments may differ. -/
/-- A processor with just these features. -/
/-- One of the portable encodings, chosen as by `encode`. -/
/-- The dialect with each vendor and each treatment of segments. -/
/-- The encodings that decode to the instruction on either vendor and with more features. -/
/-- The form's bytes, if every variation decodes them to the instruction: it allows the form, or
/-- The forms whose needs still hold on a processor with more features. -/
/-- The need still holds on a processor with more features. One that asks for a condition to fail
@[expose] public section
another lasting form with the same bytes. -/
def baseline (m : Mode) (features : List Feature) : Dialect :=
def encodePortably (base : Dialect) (i : Instr) : Option (List Byte) :=
def lastingForms (i : Instr) : List Form := (forms i).filter (·.operands.needs.all Need.lasts)
def Need.lasts : Need → Bool
def portableBytes (base : Dialect) (i : Instr) (least : Nat) (f : Form) : Option (List Byte) :=
def portableEncodings (base : Dialect) (i : Instr) : List (List Byte) :=
def variations (base : Dialect) : List Dialect :=
end Encode
end X86
may not. -/
module
namespace Encode
namespace X86
open Encode
open Insn Decode
public import X86.Encode.Encoder
structure Decode.Dialect.Extends (d base : Dialect) : Prop where
