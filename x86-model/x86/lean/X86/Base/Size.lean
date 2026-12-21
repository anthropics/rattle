-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
module

/-! Operand sizes, and the ranges of sizes that some operands are limited to. -/

@[expose] public section
namespace X86

inductive Size | b8 | b16 | b32 | b64
  deriving DecidableEq

inductive Size16Up | b16 | b32 | b64
  deriving DecidableEq

inductive Size32Up | b32 | b64
  deriving DecidableEq

inductive Size32Down | b8 | b16 | b32

inductive Size16Down | b8 | b16

inductive Size16To32 | b16 | b32
  deriving DecidableEq

abbrev Size.bits : Size → Nat
  | .b8 => 8
  | .b16 => 16
  | .b32 => 32
  | .b64 => 64

abbrev Size16Up.size : Size16Up → Size
  | .b16 => .b16
  | .b32 => .b32
