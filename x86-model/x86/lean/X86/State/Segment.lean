


















































    dpl := ring0, spareBits := accessedBit }
    kind := .dataSegment (big := false) (writable := true) (expandsDown := false)
    legacyEntry := x.slice 0 32 }
    spareBits := 0#16 }
    spareBits := accessedBit ||| granularBit }
  (rsp rip : Bits 64)
  (user kernel : Selector)
  /-- `big` selects 32-bit rather than 16-bit stack offsets. -/
  /-- Bits 40 to 55 of the descriptor as loaded, before LTR marks it busy. A host can read them. -/
  /-- Bits 40 to 55 of the descriptor, less those that the fields above hold. All 16 if a host
  /-- Conforming code runs at its caller's privilege level. -/
  /-- Indexes the local table rather than the global one. -/
  /-- Loaded from a null selector. -/
  /-- The privilege level of the descriptor. -/
  /-- The requested privilege level. -/
  /-- Unused bits above the selector. -/
  accessRights : Bits 16
  base : Bits 64
  base : Bits 64
  base : Bits 64
  Bits.ule s.rpl dpl && Bits.ule cpl dpl
  cs : Selector
  d.conforming || visibleAt cpl d.selector d.dpl
  deriving DecidableEq
  dpl : Bits 2
  flat (.codeSegment .code32 (readable := true) (conforming := false)) s dpl
  flat (.codeSegment .code64 (readable := true) (conforming := false)) s dpl
  flat (.dataSegment (big := true) (writable := true) (expandsDown := false)) s dpl
  if d.conforming then Bits.ule d.dpl cpl else d.dpl == cpl
  index : Bits 13
  isLocal : Bool
  kind : SegmentKind
  legacyEntry : Bits 32
  limit : Bits 16
  limit : Bits 32
  limit : Bits 32
  loaded an unusable or system segment. A host can read them back. -/
  match s.kind with
  match s.kind with
  match s.kind with
  match s.kind with
  match s.kind with
  match s.kind with
  match s.kind with
  rpl : Bits 2
  s.accessRights.bit 4 && (s.accessRights.bit 3 || !s.accessRights.bit 1)
  selector : Selector
  selector : Selector
  size : Size16To32
  spare : Bits 16
  spareBits : Bits 16
  table : SystemTable
  { index := x.slice 3 13, isLocal := x.bit 2, rpl := x.slice 0 2 }
  { initial s (Bits.zext 64 (s.toBits ++ 0#4)) with dpl := ring3 }
  { selector := .null rpl, base := 0#64, limit := 0#32, kind := .unusable, dpl := rpl
  { selector := s, base := 0#64, limit := Bits.allOnes 32, kind := kind, dpl := dpl
  { selector := s, base := base, limit := 0xFFFF#32
  { user := .ofBits (x.slice 48 16), kernel := .ofBits (x.slice 32 16)
  | .codeSegment _ _ _ => true
  | .codeSegment _ _ conforming => conforming
  | .codeSegment _ readable _ => readable
  | .codeSegment size _ _ => size
  | .codeSegment size _ _ => size == .code32 || size == .reserved
  | .dataSegment _ _ _ => true
  | .dataSegment _ writable _ => writable
  | .dataSegment big _ _ => big
  | .dataSegment big _ _ => if big then .code32 else .code16
  | .dataSegment big _ true => s.limit.toNat <ᵇ first && last <ᵇ (if big then 2 ^ 32 else 2 ^ 16)
  | .unusable => .code16
  | .unusable => false
  | .unusable => false
  | _ => false
  | _ => false
  | _ => false
  | _ => last ≤ᵇ s.limit.toNat
  | codeSegment (size : CodeSize) (readable conforming : Bool)
  | dataSegment (big writable expandsDown : Bool)
  | unusable
-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-! ## Segments -/
/-! ## Selectors -/
/-! ## System tables and entry points -/
/-! A segment is a window on memory with a type and a privilege level. A program names one by a
/-- 64 KB of writable data, as after a reset. -/
/-- `reserved` has both the 32-bit and the 64-bit flag set. -/
/-- A host may have left a code or read-only data segment here. -/
/-- A system table that was itself named by a selector. -/
/-- A system table whose base and limit software loads directly. SDM 3A 2.4, APM 2 4.6. -/
/-- A table in memory that the processor reads for itself; `limit` is its last offset. -/
/-- A task-state segment. Outside long mode its slots have this size. -/
/-- Code at level `cpl` may use a descriptor of level `dpl` through `s`. -/
/-- Every segment in virtual-8086 mode. -/
/-- In the 8086 modes CS may hold a data segment, whose width then gives the size. -/
/-- Loaded from a null selector. -/
/-- Starts at address 0 and has the largest limit. -/
/-- The bit A of `spareBits`. AVL, L and G follow. -/
/-- The offsets from `first` to `last` are inside the segment. -/
/-- The privilege level of the kernel. -/
/-- The privilege level of user code. -/
/-- The selector `k` entries further on. -/
/-- The selectors SYSCALL and SYSRET start from, and the entry point outside long mode. -/
/-- Where SYSENTER enters the kernel. -/
/-- Whether the segment can run at level `cpl`. -/
@[expose] public section
@[simp] abbrev ring0 : Bits 2 := 0#2
@[simp] abbrev ring3 : Bits 2 := 3#2
def accessedBit : Bits 16 := 0x0001#16
def availableBit : Bits 16 := 0x1000#16
def big (s : Segment) : Bool :=
def codeSize (s : Segment) : CodeSize :=
def conforming (s : Segment) : Bool :=
def flat (kind : SegmentKind) (s : Selector) (dpl : Bits 2) : Segment :=
def flatCode32 (s : Selector) (dpl : Bits 2) : Segment :=
def flatCode64 (s : Selector) (dpl : Bits 2) : Segment :=
def flatData (s : Selector) (dpl : Bits 2) : Segment :=
def granularBit : Bits 16 := 0x8000#16
def initial (s : Selector) (base : Bits 64) : Segment :=
def isCode (s : Segment) : Bool :=
def longBit : Bits 16 := 0x2000#16
def null (rpl : Bits 2) : Segment :=
def readable (s : Segment) : Bool :=
def Segment.contains (s : Segment) (first last : Nat) : Bool :=
def Segment.runsAt (d : Segment) (cpl : Bits 2) : Bool :=
def Segment.usableAt (d : Segment) (cpl : Bits 2) : Bool :=
def Selector.isNull (s : Selector) : Bool := s.index == 0#13 && !s.isLocal
def Selector.null (rpl : Bits 2) : Selector := ⟨0#13, false, rpl⟩
def Selector.ofBits (x : Bits 16) : Selector :=
def Selector.plus (s : Selector) (k : Bits 13) : Selector := { s with index := s.index + k }
def Selector.toBits (s : Selector) : Bits 16 := s.index ++ Bits.ofBool 1 s.isLocal ++ s.rpl
def Star.ofBits (x : Bits 64) : Star :=
def Star.toBits (s : Star) : Bits 64 := s.user.toBits ++ s.kernel.toBits ++ s.legacyEntry
def SystemSegment.empty (s : Selector) : SystemSegment := ⟨s, ⟨0#64, 0#32⟩, 0#16⟩
def SystemSegment.present (s : SystemSegment) : Bool := s.accessRights.bit 7
def SystemSegment.readOnly (s : SystemSegment) : Bool :=
def TableRegister.table (t : TableRegister) : SystemTable := ⟨t.base, Bits.zext 32 t.limit⟩
def v86 (s : Selector) : Segment :=
def visibleAt (cpl : Bits 2) (s : Selector) (dpl : Bits 2) : Bool :=
def writable (s : Segment) : Bool :=
end Segment
end X86
inductive CodeSize | code16 | code32 | code64 | reserved
inductive SegmentKind
module
namespace Segment
namespace X86
public import X86.Base.Bits
public import X86.Base.Size
SDM 3A 3.4, APM 2 4.5 to 4.8. -/
selector, an index into a table of descriptors; loading a segment register copies the descriptor.
structure Segment where
structure Selector where
structure Star where
structure Sysenter where
structure SystemSegment where
structure SystemTable where
structure TableRegister where
structure Tss extends SystemSegment where
