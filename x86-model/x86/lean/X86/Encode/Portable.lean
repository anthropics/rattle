-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
module

public import X86.Encode.Encoder

/-! Bytes that decode alike on every processor with at least the features of a given one. -/

@[expose] public section
namespace X86
open Insn Decode

/-- `d` can do all that `base` can, with the same code size. Vendor and segments may differ. -/
structure Decode.Dialect.Extends (d base : Dialect) : Prop where
  codeSize : d.mode.codeSize = base.mode.codeSize
  vex : base.mode.hasVex = true → d.mode.hasVex = true
  features : ∀ f, base.cpu.has f = true → d.cpu.has f = true
  avx10 : base.cpu.avx10Version ≤ d.cpu.avx10Version
  apx : base.apxEnabled = true → d.apxEnabled = true

namespace Encode

/-- A processor with just these features. -/
def baseline (m : Mode) (features : List Feature) : Dialect :=
  { cpu := { vendor := .intel, cpuid := fun _ _ => ⟨0#32, 0#32, 0#32, 0#32⟩,
             result := fun _ n _ => 0#n, lacksMsr := fun _ => true, features := features.contains,
             vmx := .absent }
    mode := m, apxEnabled := false, allSegments := false }

/-- The need still holds on a processor with more features. One that asks for a condition to fail
may not. -/
