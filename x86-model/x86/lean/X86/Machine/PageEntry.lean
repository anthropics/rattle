-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
module

public import X86.Base.Bits

/-! The levels of the page-table tree and the fields of an entry. SDM 3A 5.3 to 5.5, APM 2 5.4.1. -/

@[expose] public section
namespace X86

/-- `pt` tables hold the entries for the smallest pages. -/
inductive PageLevel
  | pt | pd | pdpt | pml4 | pml5
  /-- The four entries above `pd` for 32-bit addresses. They have no rights or accessed flag. -/
  | paePdpt
  /-- Tables of 4-byte entries. -/
  | pt32 | pd32
  deriving DecidableEq

/-- An entry at this level decides `2 ^ shift` bytes. -/
def PageLevel.shift : PageLevel → Nat
  | .pt | .pt32 => 12
  | .pd => 21
  | .pd32 => 22
  | .pdpt | .paePdpt => 30
  | .pml4 => 39
  | .pml5 => 48

def PageLevel.below : PageLevel → Option PageLevel
  | .pt | .pt32 => none
  | .pd => some .pt
  | .pdpt | .paePdpt => some .pd
  | .pml4 => some .pdpt
  | .pml5 => some .pml4
  | .pd32 => some .pt32

/-- The address bits that index a table. -/
def PageLevel.indexBits : PageLevel → Nat
  | .paePdpt => 2
  | .pt32 | .pd32 => 10
  | _ => 9

def PageLevel.is32 (level : PageLevel) : Bool := level == .pt32 || level == .pd32

def PageLevel.entryBytes (level : PageLevel) : Nat := if level.is32 then 4 else 8
