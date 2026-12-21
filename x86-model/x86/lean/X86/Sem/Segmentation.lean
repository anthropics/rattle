


























    ((if r.in64BitMode then longModeBase r seg else (r.segment seg).base) + offset)
    (kind : AccessKind) : Prog (Bits 64) := do
    else .shows .lastByteChecked
    if refused then refuse seg else pure (untag r la)
    let refused ← if canonicalRange r (untag r la) size then pure false else .shows .lastByteChecked
    Prog (Bits 64) :=
    Prog (Bits 64) :=
  base.msb && offset.msb && !(lastByte (base + offset) size).msb
  canonical r la && canonical r (lastByte la size)
  else (Bits.sext 64 (la.slice 0 (r.tagStart la))).setBit 63 la.msb
  else checkedData r seg la size
  else if r.efer.uaie then checkedUpper r seg la size
  else if seg != .ss || s.readable then refuse seg
  else if seg == .ds || seg == .es then do
  else refuseUnder .nullSsRaisesGp seg
  else refuseUnder .taggedSsRaisesGp seg
  if acc.isUser then la.msb else !la.msb && (acc.isFetch || guardsUserPages r.paging acc)
  if allowed && (inside || excused) then pure (start r seg offset)
  if canonicalRange r la size then .ret la else refuse seg
  if canonicalRange r la size || !valid then checked r seg la size
  if kind == .execute || !r.ignoresTags then checked r seg la size
  if r.efer.lma then canonical r base else canonicalAt 48 base
  if r.efer.uaie then Bits.sext 64 (la.slice 0 57)
  if refused then refuse seg else pure first
  let allowed := s.allows kind || (r.in8086Mode && s.isCode && (seg == .cs || kind == .read))
  let based := s.base.field 0 32 != 0 && kind != .execute
  let excused ← Prog.showsIf (if based then .basedLimitWraps else .largestLimitWraps) loose
  let first ← checked r seg (untag r la) size
  let inside := s.contains offset.toNat (offset.toNat + (size - 1))
  let la := start r seg offset
  let last := lastByte la size
  let loose := !inside && s.contains 0 (2 ^ 32 - 1)
  let refused ← if canonical r (untag r last) && Bits.ule la last then pure false
  let s := r.segment seg
  let valid := [la, lastByte la size].all fun x => canonical r (untag r x)
  match r.mode with
  r.addressWidth.wrap
  r.cr4.lass && r.efer.lma && [la, lastByte la size].any (wrongHalf r acc)
  refuse (if ← Prog.shows d then .ds else seg)
  | .execute => true
  | .fs => r.fs.base
  | .gs => r.gs.base
  | .long64 => flat r seg offset size kind
  | .read | .shadowRead => s.readable
  | .ss => .stackFault .zero
  | .write | .shadowWrite => s.writable
  | _ => .generalProtection .zero
  | _ => 0#64
  | _ => segmented r seg offset size kind
-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-! Every memory operand is an offset into one of six segments. Segmentation checks the offset
/-- A data address under AMD's tags, which only DS and ES accept. SS may raise #GP instead of #SS.
/-- A data address under Intel's tags. The address of the last byte may be untagged and checked on
/-- Base and offset are negative, and the last byte is not. -/
/-- CR4.LA57 widens a base only in long mode. -/
/-- CR4.LASS gives the lower half of the addresses to user code and the upper half to the kernel. -/
/-- In 64-bit mode. -/
/-- Outside 64-bit mode. The 8086 modes read any code segment, and write code through CS. -/
/-- The address fits the width that CR4.LA57 selects. -/
/-- The bit below the tag is copied over it. Intel keeps bit 63; AMD's tag is the top seven bits. -/
/-- The linear address of `offset`, before any check. -/
/-- The linear address of the `size` bytes at `offset` in `seg`. -/
/-- Under `d` the fault is #GP even for SS. -/
@[expose] public section
A data address may first lose a tag kept in those bits, and the sign may separate user from kernel
abbrev instructionStart (r : Regs) : Bits 64 := start r .cs r.rip
abbrev lastByte (la : Bits 64) (size : Nat) : Bits 64 := la + Bits.ofNat 64 (size - 1)
abbrev refuse (seg : Seg) : Prog (Bits 64) := .exit (.raise (fault seg))
abbrev refuseUnder (d : Choice) (seg : Seg) : Prog (Bits 64) := do
addresses. SDM 3A 3.4, 4.3, 4.4, 6.3 and 6.4, APM 2 4.5, 4.12 and 5.10. -/
and adds the segment's base, giving a linear (virtual) address. In 64-bit mode all bases but
APM 2 5.10.2, AMD erratum 1453. -/
def canonical (r : Regs) (la : Bits 64) : Bool := canonicalAt r.cr4.linearBits la
def canonicalBase (r : Regs) (base : Bits 64) : Bool :=
def canonicalRange (r : Regs) (la : Bits 64) (size : Nat) : Bool :=
def checked (r : Regs) (seg : Seg) (la : Bits 64) (size : Nat) : Prog (Bits 64) :=
def checkedData (r : Regs) (seg : Seg) (la : Bits 64) (size : Nat) : Prog (Bits 64) := do
def checkedUpper (r : Regs) (seg : Seg) (la : Bits 64) (size : Nat) : Prog (Bits 64) := do
def fault : Seg → Exception
def flat (r : Regs) (seg : Seg) (offset : Bits 64) (size : Nat) (kind : AccessKind) :
def lassViolation (r : Regs) (acc : Access) (la : Bits 64) (size : Nat) : Bool :=
def linear (r : Regs) (seg : Seg) (offset : Bits 64) (size : Nat) (kind : AccessKind) :
def longModeBase (r : Regs) : Seg → Bits 64
def Segment.allows (s : Segment) : AccessKind → Bool
def segmented (r : Regs) (seg : Seg) (offset : Bits 64) (size : Nat)
def start (r : Regs) (seg : Seg) (offset : Bits 64) : Bits 64 :=
def tagged (r : Regs) (la : Bits 64) : Bool := r.ignoresTags && untag r la != la
def untag (r : Regs) (la : Bits 64) : Bits 64 :=
def wrapsUp (base offset : Bits 64) (size : Nat) : Bool :=
def wrongHalf (r : Regs) (acc : Access) (la : Bits 64) : Bool :=
end Segmentation
end X86
its own. An access that wraps to address zero may fault (Intel erratum SRF41). -/
module
namespace Segmentation
namespace X86
public import X86.Machine.Prog
public import X86.Machine.Walk
public import X86.State.Mode
those of FS and GS count as zero, and unused top address bits must repeat the sign ("canonical").
