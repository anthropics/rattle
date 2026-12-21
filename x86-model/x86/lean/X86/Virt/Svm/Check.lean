-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
module

public import X86.Insn.System.Invalidate
public import X86.Virt.Svm.Swap

/-! What VMRUN requires of a VMCB. APM 2 15.5.1, 15.15, 15.20, 15.25.4 and Appendix B. -/

@[expose] public section
namespace X86
open Insn Sem
namespace Vmcb

def bitsIf (b : Bool) (bits : Bits 64) : Bits 64 := if b then bits else 0#64

def span (first count : Nat) : Bits 64 := bitsBelow count <<< first

/-- Encryption, reserved controls of nested paging, and virtual sampling and counters. -/
def unmodelled (c : CpuModel) : Vmcb :=
  setWords 0#16384
    [(nestedControl, span 8 3 ||| span 12 52 ||| c.bitsFor
       [(1, .sev), (2, .sevEs), (5, .transparentEncryption)]),
     (virtEnables, c.bitsFor [(2, .ibsVirt), (3, .pmcVirt)])]

/-- If the count is a power of two, higher bits are taken as reserved. -/
def asidBits (c : CpuModel) : Bits 32 :=
  let last := c.asidCount - 1#32
  if c.asidCount &&& last == 0#32 then last else Bits.allOnes 32

/-- The words of controls that have reserved bits, with the bits that are defined. -/
def partlyDefined (c : CpuModel) : List (Nat × Bits 64) :=
  [(exceptionIntercepts, ~~~bitsAt [2, 9]),
   (svmIntercepts, span 0 15 ||| span 32 (if c.has .invlpgb then 4 else 5) ||| c.bitsFor
     [(36, .tlbiControl), (37, .busLockThreshold), (38, .idleHltIntercept)]),
   (pauseFilter, bitsIf (c.has .pauseFilter) (span 48 16) |||
     bitsIf (c.has .pauseThreshold) (span 32 16)),
   (asid, (asidBits c).zext 64 ||| span 32 8 ||| c.bitsFor [(40, .eraps), (41, .eraps)]),
   (intControl, span 0 4 ||| span 16 4 ||| span 32 8 ||| bitsAt [vIrq, vIgnTpr, vIntrMasking] |||
     c.bitsFor [(vGif, .vgif), (vGifEnable, .vgif),
       (vNmi, .vnmi), (vNmiMask, .vnmi), (vNmiEnable, .vnmi),
       (x2AvicEnable, .x2avic), (avicEnable, .avic)]),
   (interruptShadow, span 0 2),
   (nestedControl, c.bitsFor [(npEnable, .nestedPaging), (gmetEnable, .gmet),
     (sssEnable, .sssCheck), (rogptEnable, .rogpt), (tlbiEnable, .tlbiControl),
     (pmlEnable, .pml)]),
   (eventInj, ~~~span 12 19),
   (virtEnables, c.bitsFor [(0, .lbrVirt), (1, .vmsaveVirt)]),
   (cleanBits, ~~~high32), (pmlIndex, span 0 16),
   (vmsaPointer, span 12 40), (vmgexitCpl, span 0 8), (busLocks, span 0 16),
   (updateIrr - 4, bitsAt [32]), (allowedSevFeatures, ~~~bitsAt [62]),
   (guestSevFeatures, span 0 62),
   (Save.specCtrl, ~~~bitsIf (c.has .specCtrlVirt) (~~~c.bitsFor AmdMsr.specCtrlBits))]

/-- The reserved words of Table B-1. -/
def unusedWords : List Nat :=
  [0x18, 0x20, 0x28, 0x30, 0xE8, 0x100, 0x128, 0x148] ++
    (List.range 9).map (0x180 + 8 * ·) ++ (List.range 65).map (0x1D8 + 8 * ·)

def defined (c : CpuModel) : Vmcb :=
  setWords (Bits.allOnes 16384) (partlyDefined c ++ unusedWords.map (·, 0#64))

def knownFlushes (v : Vmcb) (c : CpuModel) : Option (List TlbFlush) :=
  v.flushes.filter fun _ => c.has .flushByAsid || v.tlbCommand ≤ᵇ 1

/-- A separate width for guest-physical addresses is modelled only if it covers all that the
host's tables can map. -/
def plainGuestWidth (c : CpuModel) (host : Regs) : Bool :=
  let width := c.addressLeaf.eax.field 16 8
  width == 0 || (min c.physBits host.cr4.linearBits ≤ᵇ width && width ≤ᵇ c.physBits)

/-- The block without its reserved bits, but for those that an exit may copy. -/
def inForce (raw : Vmcb) : Sem Vmcb := do
  let c ← cpu
  let v : Vmcb := raw &&& defined c
  stuckUnless (raw &&& unmodelled c == 0#16384 && !c.has .fred)
  stuckUnless (!v.nests || plainGuestWidth c (← regs))
  stuckIf (← showsIf .oddVmcb (v != raw || (v.knownFlushes c).isNone))
  pure ((v.setWords [(eventInj, raw.word eventInj)]).fill [⟨intControl, 2, raw.word intControl⟩])

/-- The byte ranges behind each clean bit, then those that no defined bit covers. -/
def cleanGroups : List (List (Nat × Nat)) :=
  [[(0, 0x18), (pauseFilter + 6, 2), (tscOffset, 8)], [(iopmBase, 16)], [(asid, 4)],
   [(intControl, 8)], [(nestedControl, 8), (nestedCr3, 8), (Save.pat, 8)],
   [(Save.efer, 8), (Save.cr4, 24)], [(Save.dr7, 16)],
   [(Save.gdtr, 16), (Save.idtr, 16)], [(Save.es, 64), (Save.cpl, 1)], [(Save.cr2, 8)],
   [(Save.debugCtl, 40)], [apicBar, backingPage, logicalTable, physicalTable].map (·, 8),
   [(Save.sCet, 24)],
   [(pauseFilter, 6), (virtEnables, 8), (busLocks, 2),
    (pmlBase, 16), (Save.debugExtnCtl, 8), (Save.specCtrl, 8)]]

/-- An undefined bit, up to bit 30, is set. -/
def spareClean (v : Vmcb) : Bool := (v.word cleanBits).field 13 18 != 0

/-- With `spare`, also the fields that have no bit. -/
def markedClean (v : Vmcb) (spare : Bool) : List (Nat × Nat) :=
  let x := (v.word cleanBits).setBit 13 spare
  (cleanGroups.zipIdx.filter fun y => x.bit y.2).flatMap (·.1)

/-- The range belongs to a feature that is off. -/
def leavesOut (v : Vmcb) (first : Nat) : Bool :=
  (first == Save.debugCtl && !v.swapsBranches) ||
    ([nestedCr3, Save.pat].contains first && !v.nests) ||
    ([backingPage, physicalTable].contains first && !v.flag avicEnable) ||
    ([apicBar, logicalTable].contains first && !v.xAvic)

/-- What is marked clean and used is as this processor's last exit left it. Otherwise VMRUN is
undefined. -/
def matchesCache (v : Vmcb) (spare : Bool) (cached : Option Vmcb) : Bool :=
  (v.markedClean spare).all fun y => cached.any fun old =>
    v.leavesOut y.1 || (!old.leavesOut y.1 && (v ^^^ old).field (8 * y.1) (8 * y.2) == 0)

/-- Where the maps of ports and MSRs end. -/
def mapEnds (v : Vmcb) : List Nat :=
  [(iopmBase, 3), (msrpmBase, 2)].map fun x => (v.frame x.1 + x.2) * pageBytes

def injectsException (v : Vmcb) (test : Nat → Bool) : Bool :=
  v.injected.isOneOf [.hardwareException] && test v.injected.vector.toNat

def lacksBits (v : Vmcb) (c : CpuModel) : Bool :=
  !Bits.subsetOf (v.word Save.cr4) (Cr4.implemented c) ||
    !Bits.subsetOf (v.word Save.efer) (Efer.implemented c ||| Efer.unused) ||
    (c.has .cetSs && CetMsr.lacksBits c (v.word Save.sCet))

