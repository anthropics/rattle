-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
module

public import X86User.Abi.Limits
public import X86User.Linux.State

/-! Ranges of pages. -/

@[expose] public section
namespace X86.User.Linux

def pagesFor (a : Nat) : Nat := (a + pageBytes - 1) / pageBytes

abbrev inBytes (pages : Nat) : U64 := Bits.ofNat 64 (pages * pageBytes)

abbrev pageOf (a : U64) : Nat := a.toNat / pageBytes

/-- It is not the start of a page. -/
abbrev misaligned (a : U64) : Bool := a.field 0 12 != 0

def PageRange.of (a size : U64) : PageRange := ⟨pageOf a, pagesFor size.toNat⟩

/-- As `of`, but a size that wraps as it is rounded up counts as zero. -/
def PageRange.rounded (a size : U64) : PageRange := .of a (inBytes (pagesFor size.toNat))

def PageRange.around (a : U64) (size : Nat) : PageRange :=
  ⟨pageOf a, pagesFor (a.toNat % pageBytes + size)⟩

def PageRange.address (p : PageRange) : U64 := inBytes p.first

/-- The first page above it. -/
abbrev PageRange.stop (p : PageRange) : Nat := p.first + p.count

abbrev PageRange.span (first stop : Nat) : PageRange := ⟨first, stop - first⟩

abbrev PageRange.drop (p : PageRange) (n : Nat) : PageRange := ⟨p.first + n, p.count - n⟩

/-- The whole pages that a region gains when its end moves up. -/
def PageRange.between (low high : Nat) : PageRange := .span (pagesFor low) (pagesFor high)
