













  xs.foldl (fun w x => w.splice (8 * x.1) x.2) v
-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-! The layout of AMD's control block, as byte offsets from the start of its page.
/-- Bits of the word at `intControl`. -/
/-- Bits of the word at `nestedControl`. -/
/-- Table B-2 counts from this offset. -/
/-- The block starts with one bit for each exit code below A7H. -/
/-- The parts of a segment, after its selector. -/
@[expose] public section
APM 2 Appendix B. -/
def allowedSevFeatures : Nat := 0x138
def allowsInvlpgb (v : Vmcb) : Bool := v.control tlbiEnable
def apicBar : Nat := 0x98
def asid : Nat := 0x58
def attrib (segment : Nat) : Nat := segment + 2
def avicEnable : Nat := 31
def backingPage : Nat := 0xE0
def base (segment : Nat) : Nat := segment + 8
def branchStack : Nat := 0xA70
def brFrom : Nat := 0x678
def busLocks : Nat := 0x120
def cleanBits : Nat := 0xC0
def control (v : Vmcb) (bit : Nat) : Bool := v.bit (8 * nestedControl + bit)
def cpl : Nat := 0x4CB
def cr0 : Nat := 0x558
def cr2 : Nat := 0x640
def cr3 : Nat := 0x550
def cr4 : Nat := 0x548
def cs : Nat := 0x410
def debugCtl : Nat := 0x670
def debugExtnCtl : Nat := 0x698
def dr6 : Nat := 0x568
def dr7 : Nat := 0x560
def ds : Nat := 0x430
def efer : Nat := 0x4D0
def es : Nat := 0x400
def eventInj : Nat := 0xA8
def exceptionIntercepts : Nat := 0x8
def exitCode : Nat := 0x70
def exitInfo1 : Nat := 0x78
def exitInfo2 : Nat := 0x80
def exitIntInfo : Nat := 0x88
def flag (v : Vmcb) (bit : Nat) : Bool := v.bit (8 * intControl + bit)
def frame (v : Vmcb) (offset : Nat) : Nat := (v.word offset).toNat / pageBytes
def fs : Nat := 0x440
def gdtr : Nat := 0x460
def gmetEnable : Nat := 3
def gs : Nat := 0x450
def guestAsid (v : Vmcb) : Bits 32 := v.slice (8 * asid) 32
def guestSevFeatures : Nat := 0x140
def hostArea : Nat := 0x3E0
def idtr : Nat := 0x480
def instructionBytes : Nat := 0xD0
def intControl : Nat := 0x60
def intercepts (v : Vmcb) (code : Nat) : Bool := v.bit code
def interruptShadow : Nat := 0x68
def iopmBase : Nat := 0x40
def isstAddr : Nat := 0x5F0
def lastApic (v : Vmcb) : Nat := v.field (8 * physicalTable) 12
def ldtr : Nat := 0x470
def limit (segment : Nat) : Nat := segment + 4
def logicalTable : Nat := 0xF0
def logIndex (v : Vmcb) : Bits 64 := v.word pmlIndex &&& 0xFFFF#64
def logs (v : Vmcb) : Bool := v.nests && v.control pmlEnable
def msrpmBase : Nat := 0x48
def nestedControl : Nat := 0x90
def nestedCr3 : Nat := 0xB0
def nests (v : Vmcb) : Bool := v.control npEnable
def nextRip : Nat := 0xC8
def npEnable : Nat := 0
def pat : Nat := 0x668
def pauseCount (v : Vmcb) : Nat := (v.word pauseFilter).field 48 16
def pauseFilter : Nat := 0x38
def pauseThreshold (v : Vmcb) : Nat := (v.word pauseFilter).field 32 16
def physicalTable : Nat := 0xF8
def pmlBase : Nat := 0x1C8
def pmlEnable : Nat := 11
def pmlIndex : Nat := 0x1D0
def rax : Nat := 0x5F8
def rflags : Nat := 0x570
def rip : Nat := 0x578
def rogptEnable : Nat := 6
def rsp : Nat := 0x5D8
def sCet : Nat := 0x5E0
def setFlag (v : Vmcb) (bit : Nat) (b : Bool) : Vmcb := v.setBit (8 * intControl + bit) b
def setVTpr (v : Vmcb) (x : Bits 4) : Vmcb := v.splice (8 * intControl) x
def setWords (v : Vmcb) (xs : List (Nat × Bits 64)) : Vmcb :=
def specCtrl : Nat := 0x6E0
def ss : Nat := 0x420
def ssp : Nat := 0x5E8
def sssEnable : Nat := 4
def star : Nat := 0x600
def start : Nat := 0x400
def svmIntercepts : Nat := 0x10
def swapsBranches (v : Vmcb) : Bool := v.bit (8 * virtEnables)
def tlbCommand (v : Vmcb) : Nat := v.field (8 * tlbControl) 8
def tlbControl : Nat := 0x5C
def tlbiEnable : Nat := 7
def tr : Nat := 0x490
def tscOffset : Nat := 0x50
def updateIrr : Nat := 0x134
def vGif : Nat := 9
def vGifEnable : Nat := 25
def vIgnTpr : Nat := 20
def vIntrMasking : Nat := 24
def vIntrPrio (v : Vmcb) : Nat := (v.word intControl).field 16 4
def vIntrVector (v : Vmcb) : Bits 8 := (v.word intControl).slice 32 8
def vIrq : Nat := 8
def virtEnables : Nat := 0xB8
def virtualVmsave (v : Vmcb) : Bool := v.bit (8 * virtEnables + 1)
def vmgexitCpl : Nat := 0x118
def vmgexitRax : Nat := 0x110
def vmsaPointer : Nat := 0x108
def vNmi : Nat := 11
def vNmiEnable : Nat := 26
def vNmiMask : Nat := 12
def vTpr (v : Vmcb) : Nat := (v.word intControl).field 0 4
def word (v : Vmcb) (offset : Nat) : Bits 64 := v.slice (8 * offset) 64
def x2AvicEnable : Nat := 30
def xAvic (v : Vmcb) : Bool := v.flag avicEnable && !v.flag x2AvicEnable
end Save
end Vmcb
end X86
module
namespace Save
namespace Vmcb
namespace X86
public import X86.State.SvmState
