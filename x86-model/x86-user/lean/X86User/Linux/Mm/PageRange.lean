





























  p.toList.foldl (fun u page => u.set page (f page)) t
  t.cover p.first p.count f
  | .succ left => if test page then page else findFrom test (page + 1) left
  | .zero => page
  ⟨pageOf a, pagesFor (a.toNat % pageBytes + size)⟩
-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-! Ranges of pages. -/
/-- Above page zero and below the end of the largest user memory. -/
/-- Also past 47 bits. -/
/-- As `of`, but a size that wraps as it is rounded up counts as zero. -/
/-- As `set`, for ranges too large to list. -/
/-- It is not the start of a page. -/
/-- The address of its end does not fit in a word. -/
/-- The first page above it. -/
/-- The first page that passes the test, or else `stop`. -/
/-- The whole pages that a region gains when its end moves up. -/
@[expose] public section
abbrev inBytes (pages : Nat) : U64 := Bits.ofNat 64 (pages * pageBytes)
abbrev misaligned (a : U64) : Bool := a.field 0 12 != 0
abbrev pageOf (a : U64) : Nat := a.toNat / pageBytes
abbrev PageRange.drop (p : PageRange) (n : Nat) : PageRange := ⟨p.first + n, p.count - n⟩
abbrev PageRange.span (first stop : Nat) : PageRange := ⟨first, stop - first⟩
abbrev PageRange.stop (p : PageRange) : Nat := p.first + p.count
abbrev PageRange.toList (p : PageRange) : List Nat := List.range' p.first p.count
def anywhere : PageRange := ⟨1, userPages - 2⟩
def everywhere : PageRange := ⟨1, maxPages - 2⟩
def findFrom (test : Nat → Bool) (page : Nat) : (left : Nat) → Nat
def nowhere : PageRange := ⟨0, 0⟩
def PageRange.address (p : PageRange) : U64 := inBytes p.first
def PageRange.around (a : U64) (size : Nat) : PageRange :=
def PageRange.between (low high : Nat) : PageRange := .span (pagesFor low) (pagesFor high)
def PageRange.contains (p : PageRange) (page : Nat) : Bool := p.first ≤ᵇ page && page <ᵇ p.stop
def PageRange.countP (p : PageRange) (test : Nat → Bool) : Nat := p.toList.countP test
def PageRange.cover {α : Type} (p : PageRange) (f : Nat → α) (t : Table Nat α) : Table Nat α :=
def PageRange.disjoint (p q : PageRange) : Bool := min p.stop q.stop ≤ᵇ max p.first q.first
def PageRange.find (p : PageRange) (test : Nat → Bool) : Nat := findFrom test p.first p.count
def PageRange.isAnywhere (room : PageRange) : Bool := anywhere.count ≤ᵇ room.count
def PageRange.of (a size : U64) : PageRange := ⟨pageOf a, pagesFor size.toNat⟩
def PageRange.rounded (a size : U64) : PageRange := .of a (inBytes (pagesFor size.toNat))
def PageRange.set {α : Type} (p : PageRange) (f : Nat → α) (t : Table Nat α) : Table Nat α :=
def PageRange.valid (p : PageRange) : Bool := 0 <ᵇ p.first && p.stop <ᵇ maxPages
def PageRange.wraps (p : PageRange) : Bool := 2 ^ 64 ≤ᵇ p.stop * pageBytes
def pagesFor (a : Nat) : Nat := (a + pageBytes - 1) / pageBytes
end X86.User.Linux
module
namespace X86.User.Linux
public import X86User.Abi.Limits
public import X86User.Linux.State
