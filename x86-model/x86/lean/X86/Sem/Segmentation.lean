-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
module

public import X86.Machine.Walk
public import X86.Machine.Prog
public import X86.State.Mode

/-! Every memory operand is an offset into one of six segments. Segmentation checks the offset
and adds the segment's base, giving a linear (virtual) address. In 64-bit mode all bases but
those of FS and GS count as zero, and unused top address bits must repeat the sign ("canonical").
A data address may first lose a tag kept in those bits, and the sign may separate user from kernel
addresses. SDM 3A 3.4, 4.3, 4.4, 6.3 and 6.4, APM 2 4.5, 4.12 and 5.10. -/

@[expose] public section
namespace X86

def Segment.allows (s : Segment) : AccessKind → Bool
  | .read | .shadowRead => s.readable
  | .write | .shadowWrite => s.writable
  | .execute => true

namespace Segmentation

/-- The address fits the width that CR4.LA57 selects. -/
def canonical (r : Regs) (la : Bits 64) : Bool := canonicalAt r.cr4.linearBits la

abbrev lastByte (la : Bits 64) (size : Nat) : Bits 64 := la + Bits.ofNat 64 (size - 1)

def canonicalRange (r : Regs) (la : Bits 64) (size : Nat) : Bool :=
  canonical r la && canonical r (lastByte la size)

/-- CR4.LA57 widens a base only in long mode. -/
def canonicalBase (r : Regs) (base : Bits 64) : Bool :=
  if r.efer.lma then canonical r base else canonicalAt 48 base

/-- The bit below the tag is copied over it. Intel keeps bit 63; AMD's tag is the top seven bits. -/
def untag (r : Regs) (la : Bits 64) : Bits 64 :=
  if r.efer.uaie then Bits.sext 64 (la.slice 0 57)
  else (Bits.sext 64 (la.slice 0 (r.tagStart la))).setBit 63 la.msb

def tagged (r : Regs) (la : Bits 64) : Bool := r.ignoresTags && untag r la != la

/-- CR4.LASS gives the lower half of the addresses to user code and the upper half to the kernel. -/
def wrongHalf (r : Regs) (acc : Access) (la : Bits 64) : Bool :=
  if acc.isUser then la.msb else !la.msb && (acc.isFetch || guardsUserPages r.paging acc)

def lassViolation (r : Regs) (acc : Access) (la : Bits 64) (size : Nat) : Bool :=
  r.cr4.lass && r.efer.lma && [la, lastByte la size].any (wrongHalf r acc)

def fault : Seg → Exception
  | .ss => .stackFault .zero
  | _ => .generalProtection .zero

abbrev refuse (seg : Seg) : Prog (Bits 64) := .exit (.raise (fault seg))

/-- Under `d` the fault is #GP even for SS. -/
abbrev refuseUnder (d : Choice) (seg : Seg) : Prog (Bits 64) := do
  refuse (if ← Prog.shows d then .ds else seg)

def longModeBase (r : Regs) : Seg → Bits 64
  | .fs => r.fs.base
  | .gs => r.gs.base
  | _ => 0#64
