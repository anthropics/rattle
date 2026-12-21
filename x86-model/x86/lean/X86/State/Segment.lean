-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
module

public import X86.Base.Bits
public import X86.Base.Size

/-! A segment is a window on memory with a type and a privilege level. A program names one by a
selector, an index into a table of descriptors; loading a segment register copies the descriptor.
SDM 3A 3.4, APM 2 4.5 to 4.8. -/

@[expose] public section
namespace X86

/-- The privilege level of the kernel. -/
@[simp] abbrev ring0 : Bits 2 := 0#2

/-- The privilege level of user code. -/
@[simp] abbrev ring3 : Bits 2 := 3#2

/-! ## Selectors -/

structure Selector where
  index : Bits 13
  /-- Indexes the local table rather than the global one. -/
  isLocal : Bool
  /-- The requested privilege level. -/
  rpl : Bits 2

def Selector.toBits (s : Selector) : Bits 16 := s.index ++ Bits.ofBool 1 s.isLocal ++ s.rpl

def Selector.ofBits (x : Bits 16) : Selector :=
  { index := x.slice 3 13, isLocal := x.bit 2, rpl := x.slice 0 2 }

def Selector.null (rpl : Bits 2) : Selector := ⟨0#13, false, rpl⟩

def Selector.isNull (s : Selector) : Bool := s.index == 0#13 && !s.isLocal

/-- The selector `k` entries further on. -/
def Selector.plus (s : Selector) (k : Bits 13) : Selector := { s with index := s.index + k }

/-- Code at level `cpl` may use a descriptor of level `dpl` through `s`. -/
def visibleAt (cpl : Bits 2) (s : Selector) (dpl : Bits 2) : Bool :=
  Bits.ule s.rpl dpl && Bits.ule cpl dpl

/-! ## Segments -/

/-- `reserved` has both the 32-bit and the 64-bit flag set. -/
inductive CodeSize | code16 | code32 | code64 | reserved
  deriving DecidableEq

inductive SegmentKind
  /-- Loaded from a null selector. -/
  | unusable
  /-- Conforming code runs at its caller's privilege level. -/
  | codeSegment (size : CodeSize) (readable conforming : Bool)
  /-- `big` selects 32-bit rather than 16-bit stack offsets. -/
  | dataSegment (big writable expandsDown : Bool)

structure Segment where
  selector : Selector
  base : Bits 64
  limit : Bits 32
  kind : SegmentKind
  /-- The privilege level of the descriptor. -/
  dpl : Bits 2
  /-- Bits 40 to 55 of the descriptor, less those that the fields above hold. All 16 if a host
  loaded an unusable or system segment. A host can read them back. -/
  spareBits : Bits 16

namespace Segment

/-- The bit A of `spareBits`. AVL, L and G follow. -/
def accessedBit : Bits 16 := 0x0001#16

def availableBit : Bits 16 := 0x1000#16
def longBit : Bits 16 := 0x2000#16
def granularBit : Bits 16 := 0x8000#16

def null (rpl : Bits 2) : Segment :=
  { selector := .null rpl, base := 0#64, limit := 0#32, kind := .unusable, dpl := rpl
    spareBits := 0#16 }

/-- Starts at address 0 and has the largest limit. -/
def flat (kind : SegmentKind) (s : Selector) (dpl : Bits 2) : Segment :=
  { selector := s, base := 0#64, limit := Bits.allOnes 32, kind := kind, dpl := dpl
    spareBits := accessedBit ||| granularBit }

def flatCode64 (s : Selector) (dpl : Bits 2) : Segment :=
  flat (.codeSegment .code64 (readable := true) (conforming := false)) s dpl

def flatCode32 (s : Selector) (dpl : Bits 2) : Segment :=
  flat (.codeSegment .code32 (readable := true) (conforming := false)) s dpl

def flatData (s : Selector) (dpl : Bits 2) : Segment :=
  flat (.dataSegment (big := true) (writable := true) (expandsDown := false)) s dpl

/-- 64 KB of writable data, as after a reset. -/
def initial (s : Selector) (base : Bits 64) : Segment :=
  { selector := s, base := base, limit := 0xFFFF#32
    kind := .dataSegment (big := false) (writable := true) (expandsDown := false)
    dpl := ring0, spareBits := accessedBit }

/-- Every segment in virtual-8086 mode. -/
def v86 (s : Selector) : Segment :=
