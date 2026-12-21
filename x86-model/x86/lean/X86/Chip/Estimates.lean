-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
module

public import X86.Chip.AmdFunctions
public import X86.Chip.IntelFunctions
public import X86.Chip.Results
public import X86.Arith.Ieee

/-! The exact estimates of `1 / x` (root 1) and `1 / √x` (root 2) on the measured chips, fitted
to their outputs. The operand is scaled by a power of `2 ^ root` to lie from 1 up to `2 ^ root`.
Its position is the top 16 bits of its fraction, plus `2 ^ 16` if it is 2 or more. Lower bits
do not matter. -/

@[expose] public section
namespace X86
open Ieee

/-- AMD's corrections for 4096 positions, as 16 rows of 16 columns of 16. A set bit adds one for
that row or column, and `base` is subtracted. -/
structure EstimateBlock where
  (base rows columns : Nat)

namespace Estimates

/-- The true result for the least operand at position `p`, cut to `bits` binary places. -/
def ideal (root bits p : Nat) : Nat :=
  let power := 2 ^ (bits * root + 16) / ((2 ^ 16 + p % 2 ^ 16) * 2 ^ (p / 2 ^ 16))
  if root == 1 then power else Nat.sqrt power

/-- The middle of the run of `size` positions that holds `p`. -/
def middle (size p : Nat) : Nat := p / size * size + size / 2

/-- RCP and RSQRT on Intel, to 13 places: the middle of one of 2048 runs, rounded to nearest. -/
def intelCoarse (root p : Nat) : Nat := (ideal root 14 (middle (32 * root) p) + 1) / 2

def rcpBlocks : List EstimateBlock :=
  [⟨7929, 0x7BB4, 0x0404⟩, ⟨7476, 0x0000, 0x0000⟩, ⟨7073, 0xF490, 0x0010⟩, ⟨6711, 0x8132, 0x4924⟩,
   ⟨6384, 0x82BC, 0x2010⟩, ⟨6088, 0x0A02, 0xCFF7⟩, ⟨5817, 0x2044, 0x0000⟩, ⟨5570, 0x54F2, 0x0040⟩,
   ⟨5344, 0xFFF3, 0x7CF9⟩, ⟨5134, 0x2530, 0x319C⟩, ⟨4940, 0x0080, 0x4448⟩, ⟨4761, 0x69FF, 0x4924⟩,
   ⟨4594, 0x0000, 0xF7F6⟩, ⟨4439, 0xFDFF, 0x4A56⟩, ⟨4293, 0x48C0, 0x54AA⟩, ⟨4157, 0x0325, 0x557E⟩]

def rsqrtBlocks : List EstimateBlock :=
  [⟨8060, 0x8CD8, 0xFF03⟩, ⟨7826, 0x0000, 0xF0F0⟩, ⟨7612, 0xADFB, 0x0108⟩, ⟨7415, 0xA400, 0xFFFB⟩,
   ⟨7232, 0xCFE4, 0xD936⟩, ⟨7062, 0x032A, 0x6D25⟩, ⟨6903, 0x0000, 0x5BD6⟩, ⟨6755, 0x6007, 0x142A⟩,
   ⟨6616, 0xDBFB, 0x5540⟩, ⟨6485, 0x6040, 0xAAAA⟩, ⟨6361, 0x0000, 0x5502⟩, ⟨6245, 0x7E08, 0xEAF5⟩,
   ⟨6135, 0x5B38, 0xBF7A⟩, ⟨6030, 0xDB55, 0x694A⟩, ⟨5930, 0x0078, 0x0212⟩, ⟨5835, 0x0420, 0xA4B4⟩,
   ⟨5699, 0xADE7, 0x4924⟩, ⟨5534, 0x0000, 0xB7FF⟩, ⟨5383, 0x7FED, 0xAB56⟩, ⟨5243, 0x1B56, 0x5552⟩,
   ⟨5113, 0x800E, 0x0000⟩, ⟨4993, 0x0002, 0x42A8⟩, ⟨4882, 0xB77F, 0xF7EF⟩, ⟨4777, 0xCDAA, 0xBDEF⟩,
   ⟨4678, 0x8000, 0xD6D6⟩, ⟨4585, 0x0008, 0x2480⟩, ⟨4498, 0x4002, 0x2492⟩, ⟨4416, 0x0FC0, 0xBB6D⟩,
   ⟨4338, 0xD99E, 0x9B26⟩, ⟨4264, 0xD55A, 0x9B36⟩, ⟨4193, 0xCCDA, 0x0000⟩, ⟨4126, 0x0078, 0x0000⟩]

/-- RCP and RSQRT on AMD, to 13 places: the true value in the middle of the row, plus that at
the start of the column in the middle row, corrected by the block. -/
def amdCoarse (root p : Nat) : Nat :=
  let b := (if root == 1 then rcpBlocks else rsqrtBlocks).getD (p / 4096) ⟨0, 0, 0⟩
  let row := p / 256 % 16
  let column := p / 16 % 16
  ideal root 13 (middle 256 p) + b.rows / 2 ^ row % 2
    + ideal root 13 (middle 4096 p + 16 * column) + b.columns / 2 ^ column % 2 - b.base

/-- Where each line of `fine` starts, to 19 places. -/
def rcpStarts : List Nat :=
