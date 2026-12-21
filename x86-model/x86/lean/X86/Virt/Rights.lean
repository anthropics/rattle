












     (13, size == .code64 || size == .reserved), (14, size == .code32 || size == .reserved)]
    [(1, readable), (2, conforming), (3, true), (4, true), (7, true),
    [(1, writable), (2, down), (3, false), (4, true), (7, true), (14, big)]
   if usable && !d.isSystem then d.spareBits else rights⟩
   if usable then d.kind else .unusable, d.dpl,
  ((kindBits s.kind).foldl (fun x b => x.setBit b.1 b.2) (withoutLimit s.spareBits)).splice 5 s.dpl
  ((tableRights t.toSystemSegment).setBit 1 true).setBit 3 (t.size == .b32)
  let d : Descriptor := ⟨Bits.zext 64 rights <<< 40⟩
  match s.kind with
  | .codeSegment size readable conforming =>
  | .dataSegment big writable down =>
  | .unusable => [(7, false)]
  | .unusable => false
  | _ => true
  ⟨.ofBits (Bits.zext 16 selector), base, Bits.zext 32 limit,
-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-! Segment registers as control structures hold them. -/
/-- A loaded task is busy. -/
/-- Bits 40 to 55 of a descriptor, without the limit. -/
@[expose] public section
def kindBits : SegmentKind → List (Nat × Bool)
def rights (s : Segment) : Bits 16 :=
def segment (selector base limit : Bits 64) (rights : Bits 16) (usable : Bool) : Segment :=
def Segment.usable (s : Segment) : Bool :=
def system (s : Segment) : SystemSegment := ⟨s.selector, ⟨s.base, s.limit⟩, s.spareBits⟩
def tableRights (s : SystemSegment) : Bits 16 := withoutLimit s.accessRights
def taskRights (t : Tss) : Bits 16 :=
def withoutLimit (rights : Bits 16) : Bits 16 := rights.splice 8 0#4
end Virt
end X86
module
namespace Virt
namespace X86
public import X86.State.Descriptor
