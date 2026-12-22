









































       (vNmi, .vnmi), (vNmiMask, .vnmi), (vNmiEnable, .vnmi),
       (x2AvicEnable, .x2avic), (avicEnable, .avic)]),
       [(1, .sev), (2, .sevEs), (5, .transparentEncryption)]),
      v.injectsException [3, 4].contains)) ||
     (pmlEnable, .pml)]),
     (sssEnable, .sssCheck), (rogptEnable, .rogpt), (tlbiEnable, .tlbiControl),
     (virtEnables, c.bitsFor [(2, .ibsVirt), (3, .pmcVirt)])]
     [(36, .tlbiControl), (37, .busLockThreshold), (38, .idleHltIntercept)]),
     bitsIf (c.has .pauseThreshold) (span 32 16)),
     c.bitsFor [(vGif, .vgif), (vGifEnable, .vgif),
    !Bits.subsetOf (v.word Save.efer) (Efer.implemented c ||| Efer.unused) ||
    (!v.logs || c.aligned 12 (v.word pmlBase)) &&
    ((s.writable || r.inRealMode) && [.code16, .code32].contains d.codeSize))
    ([4, 5].contains vector && !r.in64BitMode)
    ([apicBar, logicalTable].contains first && !v.xAvic)
    ([backingPage, physicalTable].contains first && !v.flag avicEnable) ||
    ([nestedCr3, Save.pat].contains first && !v.nests) ||
    (c.has .cetSs && CetMsr.lacksBits c (v.word Save.sCet))
    (Efer.ofBits (v.word Save.efer &&& ~~~Efer.unused)).isSome &&
    (List.range 9).map (0x180 + 8 * ·) ++ (List.range 65).map (0x1D8 + 8 * ·)
    (pmlBase, 16), (Save.debugExtnCtl, 8), (Save.specCtrl, 8)]]
    (r.cr0.pe || !r.cr0.pg || v.intercepts (SvmExit.exception VectorOf.pageFault))
    (SystemFlags.ofBits (v.word Save.rflags)).vm != r.systemFlags.vm ||
    (v.apicPointers true).any (· >>> c.plainBits != 0#64) ||
    (v.injected.hasErrorCode && (v.injected.isOneOf [.external, .nmi, .softwareInterrupt] ||
    (v.injected.isOneOf [.external] && v.injected.vector == VectorOf.vmmCommunication) ||
    (v.swapsBranches && c.has .lbrStack && (v.word Save.debugExtnCtl).setBit 6 false != 0#64) ||
    (vector == 21 && !r.cr4.cet)
    3 <ᵇ v.field (8 * Save.cpl) 8 || [Save.es, Save.ss, Save.ds].any v.namesSystem ||
    [(nestedControl, span 8 3 ||| span 12 52 ||| c.bitsFor
    r.addressWidth.wrap r.rip == r.rip && !v.lacksBits c && v.avicRunnable &&
    v.apicUnaligned || v.apicReserved || codeIsData r
    v.field (8 * logicalTable) 12 != 0
    v.injectsException fun n => n == 21 && !c.reports .cetSs
    v.lacksBitsBut c [17] || !v.avicRunnable
    v.leavesOut y.1 || (!old.leavesOut y.1 && (v ^^^ old).field (8 * y.1) (8 * y.2) == 0)
    v.word (if v.nests then nestedCr3 else Save.cr3) >>> c.plainBits != 0#64 ||
    v.word Save.cr3 >>> c.physBits != 0#64 || (v.control sssEnable && !v.nests) ||
   !v.intercepts SvmExit.vmrun, v.mapEnds.any (2 ^ c.physBits <ᵇ ·), v.guestAsid == 0#32,
   (asid, (asidBits c).zext 64 ||| span 32 8 ||| c.bitsFor [(40, .eraps), (41, .eraps)]),
   (cleanBits, ~~~high32), (pmlIndex, span 0 16),
   (eventInj, ~~~span 12 19),
   (guestSevFeatures, span 0 62),
   (intControl, span 0 4 ||| span 16 4 ||| span 32 8 ||| bitsAt [vIrq, vIgnTpr, vIntrMasking] |||
   (interruptShadow, span 0 2),
   (nestedControl, c.bitsFor [(npEnable, .nestedPaging), (gmetEnable, .gmet),
   (pauseFilter, bitsIf (c.has .pauseFilter) (span 48 16) |||
   (Save.specCtrl, ~~~bitsIf (c.has .specCtrlVirt) (~~~c.bitsFor AmdMsr.specCtrlBits))]
   (svmIntercepts, span 0 15 ||| span 32 (if c.has .invlpgb then 4 else 5) ||| c.bitsFor
   (updateIrr - 4, bitsAt [32]), (allowedSevFeatures, ~~~bitsAt [62]),
   (v.apicPointers false).any (·.field c.physBits (52 - c.physBits) != 0),
   (virtEnables, c.bitsFor [(0, .lbrVirt), (1, .vmsaveVirt)]),
   (vmsaPointer, span 12 40), (vmgexitCpl, span 0 8), (busLocks, span 0 16),
   [(intControl, 8)], [(nestedControl, 8), (nestedCr3, 8), (Save.pat, 8)],
   [(pauseFilter, 6), (virtEnables, 8), (busLocks, 2),
   [(Save.debugCtl, 40)], [apicBar, backingPage, logicalTable, physicalTable].map (·, 8),
   [(Save.efer, 8), (Save.cr4, 24)], [(Save.dr7, 16)],
   [(Save.gdtr, 16), (Save.idtr, 16)], [(Save.es, 64), (Save.cpl, 1)], [(Save.cr2, 8)],
   [(Save.sCet, 24)],
   [Save.cr0, Save.dr6, Save.dr7].any (v.word · >>> 32 != 0#64),
   if v.flag avicEnable then v.apicLimit c <ᵇ v.lastApic else v.flag x2AvicEnable,
   r.cr4.cet && !r.cr0.wp,
   r.efer.lme && r.cr0.pg && (!r.cr4.pae || !r.cr0.pe || r.cs.codeSize == .reserved),
   v.control sssEnable && !v.nests && host.cr4.pae && host.efer.nxe,
   v.flag vNmiEnable && !v.intercepts SvmExit.nmi,
   v.injected.isOneOf [.reserved, .privilegedException, .softwareException, .other],
   v.injectsException (!injectable r ·),
   v.lacksBitsBut c (Efer.optional.map (·.1)), r.efer.lma && v.word Save.cr3 >>> 52 != 0#64,
   v.nests && (!host.cr0.pg || !PagingMsr.validPat r.pat)].contains true
  !Bits.subsetOf (v.word Save.cr4) (Cr4.implemented c) ||
  ([10, 11, 17].contains vector && !r.cr0.pe) || (vector == 14 && !r.cr0.pg) ||
  (cleanGroups.zipIdx.filter fun y => x.bit y.2).flatMap (·.1)
  (Efer.known (v.word Save.efer)).lma != r.efer.lma ||
  (first == Save.debugCtl && !v.swapsBranches) ||
  (v.markedClean spare).all fun y => cached.any fun old =>
  (v.nests || !v.flag avicEnable) && (v.apicPointers false).all (· >>> 52 == 0#64)
  [!r.efer.svme, r.cr0.nw && !r.cr0.cd,
  [(exceptionIntercepts, ~~~bitsAt [2, 9]),
  [(iopmBase, 3), (msrpmBase, 2)].map fun x => (v.frame x.1 + x.2) * pageBytes
  [0, 1, 3, 6, 7, 8, 10, 11, 12, 13, 14, 16, 17, 18, 19, 21, 28, 29, 30].contains vector ||
  [0x18, 0x20, 0x28, 0x30, 0xE8, 0x100, 0x128, 0x148] ++
  [[(0, 0x18), (pauseFilter + 6, 2), (tscOffset, 8)], [(iopmBase, 16)], [(asid, 4)],
  [apicBar, backingPage, logicalTable, physicalTable].any (v.word · >>> 52 != 0#64) ||
  d.present && !d.isSystem && d.type.field 2 2 != 1 && (s.isCode || r.inV86Mode ||
  else if bad v && !rest.mayRefuse c then pure true else anyBool
  else if v.mayRefuse c then do pure (!(← anyBool))
  else if v.usuallyIllegal c then do pure (!(← shows .svmEffectsFree))
  else if ← showsIf .svmEffectsFree (v.usuallyLegal r) then pure true
  else if ← showsIf .vmrunChecksPdptes (r.paging.usesPae && !v.nests) then hasBadPdpte r.paging
  else pure false
  if !v.injected.valid || bad rest then pure false
  if c.asidCount &&& last == 0#32 then last else Bits.allOnes 32
  if v.flag avicEnable then (backingPage :: physicalTable :: more).map v.word else []
  if v.illegal c host r then pure true
  if v.xAvic then 255 else if c.has .x2avicExtended then 4095 else 511
  lacksBits (v.setWords [(Save.efer, v.word Save.efer &&& ~~~bitsAt eferBits)]) c
  let bad := fun (x : Vmcb) => x.illegal c host r || x.usuallyIllegal c
  let c ← cpu
  let c ← cpu
  let c ← cpu
  let d := v.descriptor Save.cs
  let last := c.asidCount - 1#32
  let more := if all || v.xAvic then [apicBar, logicalTable] else []
  let rest := v.setWords [(eventInj, 0#64)]
  let s := d.segment (.null ring0)
  let v : Vmcb := raw &&& defined c
  let width := c.addressLeaf.eax.field 16 8
  let x := (v.word cleanBits).setBit 13 spare
  match r.cs.kind with
  pure ((v.setWords [(eventInj, raw.word eventInj)]).fill [⟨intControl, 2, raw.word intControl⟩])
  r.consistent && !r.cr0.cd && v.hasAsid c && v.usableCode r &&
  setWords (Bits.allOnes 16384) (partlyDefined c ++ unusedWords.map (·, 0#64))
  setWords 0#16384
  stuckIf (← showsIf .oddVmcb (v != raw || (v.knownFlushes c).isNone))
  stuckUnless (!v.nests || plainGuestWidth c (← regs))
  stuckUnless (raw &&& unmodelled c == 0#16384 && !c.has .fred)
  v.flag avicEnable && [apicBar, backingPage, logicalTable].any fun x => v.field (8 * x) 12 != 0
  v.flushes.filter fun _ => c.has .flushByAsid || v.tlbCommand ≤ᵇ 1
  v.injected.isOneOf [.hardwareException] && test v.injected.vector.toNat
  v.injectsException (foreign r) || (r.cr4.cet && r.cet.user.shStkEn && r.systemFlags.vm)
  v.lacksBits c.asReported || v.mapEnds.any (2 ^ c.plainBits ≤ᵇ ·) || !v.hasAsid c ||
  v.roots.any (· >>> 52 != 0#64) || v.injectsException [28, 29].contains ||
  v.word Save.cr3 :: if v.nests then [v.word nestedCr3] else []
  width == 0 || (min c.physBits host.cr4.linearBits ≤ᵇ width && width ≤ᵇ c.physBits)
  | .dataSegment _ writable _ => !r.in8086Mode || !writable
  | _ => false
-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-! What VMRUN requires of a VMCB. APM 2 15.5.1, 15.15, 15.20, 15.25.4 and Appendix B. -/
/-- `r` holds the guest's registers. -/
/-- A separate width for guest-physical addresses is modelled only if it covers all that the
/-- An undefined bit, up to bit 30, is set. -/
/-- CS is data that does not act as code would, though APM 2 15.5.1 ignores its type. -/
/-- CS is present, has no system type and does not expand down. Outside virtual-8086 mode it is
/-- Encryption, reserved controls of nested paging, and virtual sampling and counters. -/
/-- If the count is a power of two, higher bits are taken as reserved. -/
/-- Paged real mode needs page faults intercepted (APM 2 15.19), and only 64-bit code may start
/-- The block without its reserved bits, but for those that an exit may copy. -/
/-- The byte ranges behind each clean bit, then those that no defined bit covers. -/
/-- The guest's mode does not raise the exception. -/
/-- The manual neither clearly allows nor clearly refuses these. -/
/-- The pointers that AVIC uses, or all four. -/
/-- The range belongs to a feature that is off. -/
/-- The reserved words of Table B-1. -/
/-- The vector names an exception; 64-bit code has no #OF or #BR. APM 2 8.2. -/
/-- The words of controls that have reserved bits, with the bits that are defined. -/
/-- These bits are reserved even while AVIC is off. -/
/-- Usually accepted, though the manual refuses a user shadow stack in virtual-8086 mode. -/
/-- Usually refused, among them the exceptions of encrypted guests. EFER.MCOMMIT is accepted
/-- What is marked clean and used is as this processor's last exit left it. Otherwise VMRUN is
/-- Where the maps of ports and MSRs end. -/
/-- Whether a VMCB that was refused would have passed without its event. -/
/-- With `spare`, also the fields that have no bit. -/
@[expose] public section
above 4 GiB (AMD erratum 1393). -/
code, or data as after a reset. -/
def apicLimit (v : Vmcb) (c : CpuModel) : Nat :=
def apicPointers (v : Vmcb) (all : Bool) : List (Bits 64) :=
def apicReserved (v : Vmcb) : Bool :=
def apicUnaligned (v : Vmcb) : Bool :=
def asidBits (c : CpuModel) : Bits 32 :=
def avicRunnable (v : Vmcb) : Bool :=
def bitsIf (b : Bool) (bits : Bits 64) : Bits 64 := if b then bits else 0#64
def cleanGroups : List (List (Nat × Nat)) :=
def codeIsData (r : Regs) : Bool :=
def contradicts (v : Vmcb) (r : Regs) : Bool :=
def defined (c : CpuModel) : Vmcb :=
def foreign (r : Regs) (vector : Nat) : Bool :=
def hasAsid (v : Vmcb) (c : CpuModel) : Bool := Bits.ult v.guestAsid c.asidCount
def illegal (v : Vmcb) (c : CpuModel) (host r : Regs) : Bool :=
def inForce (raw : Vmcb) : Sem Vmcb := do
def injectable (r : Regs) (vector : Nat) : Bool :=
def injectsException (v : Vmcb) (test : Nat → Bool) : Bool :=
def knownFlushes (v : Vmcb) (c : CpuModel) : Option (List TlbFlush) :=
def lacksBits (v : Vmcb) (c : CpuModel) : Bool :=
def lacksBitsBut (v : Vmcb) (c : CpuModel) (eferBits : List Nat) : Bool :=
def leavesOut (v : Vmcb) (first : Nat) : Bool :=
def mapEnds (v : Vmcb) : List Nat :=
def markedClean (v : Vmcb) (spare : Bool) : List (Nat × Nat) :=
def matchesCache (v : Vmcb) (spare : Bool) (cached : Option Vmcb) : Bool :=
def mayRefuse (v : Vmcb) (c : CpuModel) : Bool :=
def partlyDefined (c : CpuModel) : List (Nat × Bits 64) :=
def plainGuestWidth (c : CpuModel) (host : Regs) : Bool :=
def refusedForEvent (v : Vmcb) (host r : Regs) : Sem Bool := do
def refuses (v : Vmcb) (host r : Regs) : Sem Bool := do
def roots (v : Vmcb) : List (Bits 64) :=
def runnable (v : Vmcb) (c : CpuModel) (r : Regs) : Bool :=
def span (first count : Nat) : Bits 64 := bitsBelow count <<< first
def spareClean (v : Vmcb) : Bool := (v.word cleanBits).field 13 18 != 0
def unmodelled (c : CpuModel) : Vmcb :=
def unusedWords : List Nat :=
def usableCode (v : Vmcb) (r : Regs) : Bool :=
def usuallyIllegal (v : Vmcb) (c : CpuModel) : Bool :=
def usuallyLegal (v : Vmcb) (r : Regs) : Bool :=
end Vmcb
end X86
host's tables can map. -/
module
namespace Vmcb
namespace X86
open Insn Sem
public import X86.Insn.System.Invalidate
public import X86.Virt.Svm.Swap
undefined. -/
without the feature. -/
