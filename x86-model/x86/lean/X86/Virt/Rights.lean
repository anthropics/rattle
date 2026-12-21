-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
module

public import X86.State.Descriptor

/-! Segment registers as control structures hold them. -/

@[expose] public section
namespace X86

def Segment.usable (s : Segment) : Bool :=
  match s.kind with
  | .unusable => false
  | _ => true

namespace Virt

def kindBits : SegmentKind → List (Nat × Bool)
  | .unusable => [(7, false)]
  | .codeSegment size readable conforming =>
    [(1, readable), (2, conforming), (3, true), (4, true), (7, true),
     (13, size == .code64 || size == .reserved), (14, size == .code32 || size == .reserved)]
  | .dataSegment big writable down =>
