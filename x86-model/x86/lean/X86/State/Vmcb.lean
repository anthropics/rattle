-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
module

public import X86.State.SvmState

/-! The layout of AMD's control block, as byte offsets from the start of its page.
APM 2 Appendix B. -/

@[expose] public section
namespace X86
namespace Vmcb

def word (v : Vmcb) (offset : Nat) : Bits 64 := v.slice (8 * offset) 64
def frame (v : Vmcb) (offset : Nat) : Nat := (v.word offset).toNat / pageBytes
def setWords (v : Vmcb) (xs : List (Nat × Bits 64)) : Vmcb :=
  xs.foldl (fun w x => w.splice (8 * x.1) x.2) v

/-- The block starts with one bit for each exit code below A7H. -/
def intercepts (v : Vmcb) (code : Nat) : Bool := v.bit code

def exceptionIntercepts : Nat := 0x8
def svmIntercepts : Nat := 0x10
def pauseFilter : Nat := 0x38
def iopmBase : Nat := 0x40
def msrpmBase : Nat := 0x48
def tscOffset : Nat := 0x50
def asid : Nat := 0x58
def tlbControl : Nat := 0x5C
def intControl : Nat := 0x60
def interruptShadow : Nat := 0x68
def exitCode : Nat := 0x70
def exitInfo1 : Nat := 0x78
def exitInfo2 : Nat := 0x80
def exitIntInfo : Nat := 0x88
def nestedControl : Nat := 0x90
def apicBar : Nat := 0x98
def eventInj : Nat := 0xA8
def nestedCr3 : Nat := 0xB0
def virtEnables : Nat := 0xB8
def cleanBits : Nat := 0xC0
def nextRip : Nat := 0xC8
def instructionBytes : Nat := 0xD0
def backingPage : Nat := 0xE0
def logicalTable : Nat := 0xF0
def physicalTable : Nat := 0xF8
def vmsaPointer : Nat := 0x108
def vmgexitRax : Nat := 0x110
def vmgexitCpl : Nat := 0x118
def busLocks : Nat := 0x120
def updateIrr : Nat := 0x134
def allowedSevFeatures : Nat := 0x138
def guestSevFeatures : Nat := 0x140
def pmlBase : Nat := 0x1C8
def pmlIndex : Nat := 0x1D0
def hostArea : Nat := 0x3E0

namespace Save
/-- Table B-2 counts from this offset. -/
def start : Nat := 0x400
def es : Nat := 0x400
def cs : Nat := 0x410
def ss : Nat := 0x420
def ds : Nat := 0x430
def fs : Nat := 0x440
def gs : Nat := 0x450
def gdtr : Nat := 0x460
def ldtr : Nat := 0x470
def idtr : Nat := 0x480
def tr : Nat := 0x490
def cpl : Nat := 0x4CB
def efer : Nat := 0x4D0
