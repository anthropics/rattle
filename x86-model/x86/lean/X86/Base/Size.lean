



















  deriving DecidableEq
  deriving DecidableEq
  deriving DecidableEq
  deriving DecidableEq
  | .b16 => .b16
  | .b16 => .b16
  | .b16 => .b16
  | .b16 => .b16
  | .b16 => 16
  | .b32 => .b32
  | .b32 => .b32
  | .b32 => .b32
  | .b32 => .b32
  | .b32 => .b32
  | .b32 => 32
  | .b64 => .b64
  | .b64 => .b64
  | .b64 => .b64
  | .b64 => 64
  | .b8 => .b8
  | .b8 => .b8
  | .b8 => 8
-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-! Operand sizes, and the ranges of sizes that some operands are limited to. -/
@[expose] public section
abbrev Size.bits : Size → Nat
abbrev Size16Down.size : Size16Down → Size
abbrev Size16To32.size : Size16To32 → Size
abbrev Size16Up.bits (s : Size16Up) : Nat := s.size.bits
abbrev Size16Up.bytes (s : Size16Up) : Nat := s.size.bytes
abbrev Size16Up.size : Size16Up → Size
abbrev Size32Down.size : Size32Down → Size
abbrev Size32Up.bits (s : Size32Up) : Nat := s.size.bits
abbrev Size32Up.bytes (s : Size32Up) : Nat := s.size.bytes
abbrev Size32Up.size : Size32Up → Size
def Size.bytes (sz : Size) : Nat := sz.bits / 8
def Size32Up.embed : Size32Up → Size16Up
end X86
inductive Size | b8 | b16 | b32 | b64
inductive Size16Down | b8 | b16
inductive Size16To32 | b16 | b32
inductive Size16Up | b16 | b32 | b64
inductive Size32Down | b8 | b16 | b32
inductive Size32Up | b32 | b64
module
namespace X86
