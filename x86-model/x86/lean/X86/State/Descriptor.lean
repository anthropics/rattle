-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
module

public import X86.State.Regs

/-! The fields of an 8-byte descriptor. SDM 3A 3.4.5, APM 2 4.7 and 4.8. -/

@[expose] public section
namespace X86

structure Descriptor where
  bits : Bits 64

namespace Descriptor

def accessed (d : Descriptor) : Bool := d.bits.bit 40

def setAccessed (d : Descriptor) : Descriptor := ⟨d.bits.setBit 40 true⟩

def isSystem (d : Descriptor) : Bool := !d.bits.bit 44

def present (d : Descriptor) : Bool := d.bits.bit 47

def dpl (d : Descriptor) : Bits 2 := d.bits.slice 45 2

/-- The type field with the bit above it, so tables and gates are below 16. -/
def type (d : Descriptor) : Bits 5 := d.bits.slice 40 5

def localTable : Bits 5 := 2#5

def taskGate : Bits 5 := 5#5

def availableTask : Bits 5 := 9#5

def busyTask : Bits 5 := 11#5

def callGate : Bits 5 := 12#5

def interruptGate : Bits 5 := 14#5

def trapGate : Bits 5 := 15#5

/-- `wanted` is a 32-bit type. Outside long mode its 16-bit form, which is 8 lower, also matches. -/
def hasType (d : Descriptor) (r : Regs) (wanted : Bits 5) : Bool :=
  d.type == wanted || (!r.efer.lma && d.type ||| 8#5 == wanted)

def systemSize (d : Descriptor) : Size16To32 := if d.bits.bit 43 then .b32 else .b16

