



















  /-- Tables of 4-byte entries. -/
  /-- The four entries above `pd` for 32-bit addresses. They have no rights or accessed flag. -/
  deriving DecidableEq
  e.tableType + 4 * Bits.field e (if level.shift == 12 then 7 else 12) 1
  if level.is32 then Bits.zext 64 (Bits.zext 32 e) else e
  match level with
  | .paePdpt => 2
  | .pd => 21
  | .pd => some .pt
  | .pd32 => 22
  | .pd32 => Bits.field e 13 8 * 2 ^ 32 + Bits.field e 22 10 * 2 ^ 22
  | .pd32 => some .pt32
  | .pdpt | .paePdpt => 30
  | .pdpt | .paePdpt => some .pd
  | .pml4 => 39
  | .pml4 => some .pdpt
  | .pml5 => 48
  | .pml5 => some .pml4
  | .pt | .pt32 => 12
  | .pt | .pt32 => none
  | .pt32 | .pd32 => 10
  | _ => 9
  | _ => e.frame level.shift
  | paePdpt
  | pt | pd | pdpt | pml4 | pml5
  | pt32 | pd32
-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-! The levels of the page-table tree and the fields of an entry. SDM 3A 5.3 to 5.5, APM 2 5.4.1. -/
/-- `pt` tables hold the entries for the smallest pages. -/
/-- A 4 MiB page of 32-bit paging has address bits 32 to 39 in bits 13 to 20 of its entry. -/
/-- A 4-byte entry is the lower half. -/
/-- Above `pt`: the entry maps a large page instead of naming a table. -/
/-- Also sets the accessed flag. -/
/-- An entry at this level decides `2 ^ shift` bytes. -/
/-- The address bits that index a table. -/
/-- The address held in bits `low` to 51. -/
/-- The bytes that an entry at `level` has, with zeros above. -/
/-- The index of the memory type of the table this entry names. -/
/-- The index of the page's memory type. Its top bit, PAT, is bit 7 of the entry for a 4 KiB page
@[expose] public section
abbrev accessed (e : PageEntry) : Bool := Bits.bit e 5
abbrev dirty (e : PageEntry) : Bool := Bits.bit e 6
abbrev global (e : PageEntry) : Bool := Bits.bit e 8
abbrev key (e : PageEntry) : Bits 4 := Bits.slice e 59 4
abbrev large (e : PageEntry) : Bool := Bits.bit e 7
abbrev noExecute (e : PageEntry) : Bool := Bits.bit e 63
abbrev PageEntry := Bits 64
abbrev present (e : PageEntry) : Bool := Bits.bit e 0
abbrev user (e : PageEntry) : Bool := Bits.bit e 2
abbrev writable (e : PageEntry) : Bool := Bits.bit e 1
and bit 12 for a larger one. SDM 3A 5.9.2. -/
def frame (e : PageEntry) (low : Nat) : Nat := Bits.field e low (52 - low) * 2 ^ low
def pageBase (e : PageEntry) (level : PageLevel) : Nat :=
def PageLevel.below : PageLevel → Option PageLevel
def PageLevel.entryBytes (level : PageLevel) : Nat := if level.is32 then 4 else 8
def PageLevel.indexBits : PageLevel → Nat
def PageLevel.is32 (level : PageLevel) : Bool := level == .pt32 || level == .pd32
def PageLevel.shift : PageLevel → Nat
def pageType (e : PageEntry) (level : PageLevel) : Nat :=
def setAccessed (e : PageEntry) : PageEntry := e ||| 0x20#64
def setDirty (e : PageEntry) : PageEntry := e ||| 0x60#64
def tableType (e : PageEntry) : Nat := Bits.field e 3 2
def trim (e : PageEntry) (level : PageLevel) : PageEntry :=
end PageEntry
end X86
inductive PageLevel
module
namespace PageEntry
namespace X86
public import X86.Base.Bits
