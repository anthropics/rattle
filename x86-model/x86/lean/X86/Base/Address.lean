-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
module

public import X86.Base.Bits
public import X86.Base.Table
public import X86.Base.Size

/-! Addresses, and values laid out in memory. -/

@[expose] public section
namespace X86

abbrev PAddr := Nat

abbrev pageBytes : Nat := 4096

/-- The size of a cache line. -/
abbrev lineBytes : Nat := 64

/-- The address of each byte of an access. Data accesses list the lowest byte first. -/
abbrev Loc := List PAddr

/-- A value as wide as a location. -/
abbrev Loc.Value (loc : Loc) := Bits (8 * loc.length)

/-- Bytes with their addresses. -/
abbrev Bytes := List (PAddr × Byte)

/-- One byte of a read-modify-write. -/
structure ByteUpdate where
  addr : PAddr
  (old new : Byte)

abbrev Contents := Table PAddr Byte
