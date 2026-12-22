


































     (0x808#32, .tpr), (0x80A#32, .ppr), (0x80B#32, .eoi),
     (0x80D#32, .ldr), (0x80F#32, .svr), (0x828#32, .esr),
     (0x82F#32, .lvt .cmci), (0x830#32, .icr), (0x832#32, .lvtTimer),
     (0x833#32, .lvt .thermal), (0x834#32, .lvt .counters), (0x835#32, .lvt .lint0),
     (0x836#32, .lvt .lint1), (0x837#32, .lvt .error), (0x838#32, .initialCount),
     (0x839#32, .currentCount), (0x83E#32, .divConf), (0x83F#32, .selfIpi)]
     (0x850#32, .lvt (.extended word))]
    (maybe (writeApic (·.note .receivedIllegal)))
    [(0x1B#32, base), (0x6E0#32, .tscDeadline), (0x802#32, .id), (0x803#32, .version),
    [(0x810#32, isr word), (0x818#32, .tmr word), (0x820#32, .irr word),
    anyOf v [v &&& ~~~bits]
    anyWithin (Bits.ofFlags 64 [(2, free), (3, free), (6, missedIllegal a), (7, free)])
    Bits.ofFlags 64 [(8, a.enabled), (9, a.focusOff), (12, a.suppressEoiBroadcast)]
    enabled := enabled, spuriousVector := v.slice 0 8, focusOff := v.bit 9
    expectErrors
    expectErrors
    expectErrors
    gpIf (!(← showsBare .apicCornersFree))
    let unused := bitsBelow 8 ||| Bits.ofFlags 64 [(9, true), (10, !c.has .x2apic)]
    lvt := Table.ofFn fun s => Lvt.maskIf (!enabled) (a.lvt.get s) }
    Lvt.writeTimer v
    maybe gp
    noteMissed a
    noteMissed a
    some ((bitsBelow c.physBits ||| amd (bitsBelow 52)) &&& ~~~unused)
    some (basicBits ||| amd modeBits ||| Bits.ofFlags 64 [(17, true), (18, c.has .tscDeadline)])
    suppressEoiBroadcast := suppressesEoi v
    timer.masked := a.timer.masked || !enabled
    timerPending := if enabled then a.timerPending else none
    writeEsr a
    writeSvr v
  !a.enabled || (!a.timer.masked && !legalVector a.timer.vector)
  (blocks.lookup (index &&& ~~~7#32)).or (single.lookup index)
  /-- One 32-bit word of a set of vectors. -/
  0xFEE00000#64 ||| Bits.ofFlags 64 [(8, bootstrap), (10, x2Mode), (11, true)]
  Bits.zext 64 a.spuriousVector |||
  else do pure ((← regs).cr8 ++ a.subPriority)
  gpIf (!(reg.writable c).any (Bits.subsetOf v))
  gpIf (if en then a.x2Mode && !extd else extd)
  Icr.send v
  if amd then mayGpIf refused else gpIf refused
  if Bits.ult (priorityClass task) busy then busy ++ 0#4 else task
  if v &&& bits == 0#64 then pure v else do
  if ← showsIf .tprReadPassesCr8 a.priorityMoved then anyBits 8
  inRange index && !(c.hasQuirk .amdApic && (index == 0x809#32 || index >>> 4 == 0x84#32))
  let a ← ask .readApic
  let a ← ask .readApic
  let amd := fun (bits : Bits 64) => if c.hasQuirk .amdApic then bits else 0#64
  let amd ← quirk .amdApic
  let blocks :=
  let bootstrap ← anyOf bsp (if ← quirk .amdApic then [a.bsp] else [])
  let bsp := v.bit 8
  let c ← cpu
  let completes ← if amd then anyBool else pure true
  let en := v.bit 11
  let enabled := softwareEnabled v
  let extd := v.bit 10
  let free ← shows .apicErrorsFree
  let kept := if refused then v.setBit 12 false else v
  let kept ← if task == top then showsBare .apicCornersFree else pure true
  let kept ← keptOf v (reg.doubtful c)
  let low := if kept then seen.slice 0 4 else 0#4
  let own := (← cpu).apicId
  let refused ← if suppressesEoi v then do pure (!(← readVersion).bit 24) else pure false
  let seen ← readTpr a
  let single :=
  let taken := Icr.shorthand v == .self || (a.enabled && (Icr.destination own v).includes own)
  let task := priorityClass seen
  let top := priorityClass (a.isr.highest.getD 0#8)
  let untracked ←
  let virtual ← anyBoolIf ((← cpu).has .hypervisor)
  let word := index.slice 0 3
  match reg with
  match reg, a.timer.countdown with
  match ← askPlatform (.readMsr 0x803#32) with
  mayGpIf (bsp != a.bsp)
  pure (Bits.zext 64 (processorPriority (task ++ low) top))
  reg.assign a kept
  stuckUnless (v == baseBits bsp extd)
  unlessShown .apicWriteKeepsBuffer (fence .drain)
  when ((← quirk .amdApic) && !virtual) orderLoads
  when ((← quirk .amdApic) && missedIllegal (← ask .readApic))
  when (missedIllegal a) (maybe (Icr.report .receivedIllegal))
  when (v &&& reg.doubtful c != 0#64 && c.hasQuirk .amdApic) do
  whenShown .apicErrorsFree (writeApic (·.note .notAccepted))
  whenShownIf .apicErrorsFree (!taken) (Icr.report .notAccepted)
  writeApic fun a => setSvr kept (if completes && !softwareEnabled v then a.admitTimer else a)
  writeApic fun b => { b with bsp := bootstrap, x2Mode := extd }
  writeApic fun b => { b with esr := b.newErrors ||| untracked.slice 0 8, newErrors := 0#8 }
  { a with
  | .base =>
  | .base => serialize
  | .base => writeBase a v
  | .base | .tscDeadline => false
  | .base, _ => pure (baseBits a.bsp a.x2Mode)
  | .currentCount, .counting periodic initial now => Lvt.readCount periodic initial now
  | .currentCount, _ | .tscDeadline, _ => pure 0#64
  | .divConf => Lvt.writeDivider (v.slice 0 4)
  | .divConf => some (bitsAt [0, 1, 3])
  | .divConf, _ => pure (Bits.zext 64 a.divider)
  | .eoi => writeEoi
  | .eoi | .esr => some 0#64
  | .eoi, _ | .selfIpi, _ => gp
  | .esr => do
  | .esr, _ => pure (Bits.zext 64 a.esr)
  | .icr => bitsAt [12]
  | .icr => some icrBits
  | .icr => writeIcr a v
  | .icr, _ => anyWithin icrBits
  | .id, _ => do return Bits.zext 64 (← cpu).apicId
  | .initialCount => setCountdown (Lvt.startCount (Bits.zext 32 v))
  | .initialCount => some (bitsBelow 32)
  | .initialCount, countdown => Lvt.readInitial countdown
  | .irr word, _ => pure (Bits.zext 64 (a.irr.lane 32 word.toNat))
  | .isr word, _ => pure (Bits.zext 64 (a.isr.lane 32 word.toNat))
  | .ldr, _ => do return Bits.zext 64 (logicalId (← cpu).apicId)
  | .lvt (.extended n) => c.hasQuirk .amdApic && !c.lacksMsr (0x850#32 + Bits.zext 32 n)
  | .lvt .cmci => !c.hasQuirk .amdApic && !c.lacksMsr 0x82F#32
  | .lvt .error => some (basicBits ||| amd modeBits)
  | .lvt .lint0 | .lvt .lint1 => Bits.ofFlags 64 [(13, c.hasQuirk .amdApic)]
  | .lvt .lint0 | .lvt .lint1 => some (basicBits ||| modeBits ||| pinBits)
  | .lvt _ => some (basicBits ||| modeBits)
  | .lvt s => Lvt.write v s
  | .lvt s, _ => Lvt.read a s
  | .lvtTimer =>
  | .lvtTimer => do
  | .lvtTimer, .counting periodic _ _ => pure (Lvt.timerBits a periodic false)
  | .lvtTimer, .deadline _ => pure (Lvt.timerBits a false true)
  | .ppr, _ => readPpr a
  | .selfIpi => Icr.sendToSelf (v.slice 0 8)
  | .svr => Bits.ofFlags 64 [(9, !c.hasQuirk .amdApic)]
  | .svr => do
  | .svr => some (bitsBelow 10 ||| bitsAt [12])
  | .svr, _ => pure (svrBits a)
  | .tmr word, _ => pure (Bits.zext 64 (a.tmr.lane 32 word.toNat))
  | .tpr => setTpr (v.slice 0 8)
  | .tpr | .selfIpi => some (bitsBelow 8)
  | .tpr, _ => do return Bits.zext 64 (← readTpr a)
  | .tscDeadline => c.has .tscDeadline
  | .tscDeadline => Lvt.writeDeadline v
  | .tscDeadline => some everyBit
  | .tscDeadline, .deadline due => pure (if due == 0#64 then due else due + a.timerEarly)
  | .version, _ => readVersion
  | _ => 0#64
  | _ => none
  | _ => pure ()
  | _ => pure ()
  | _ => true
  | _ => true
  | base | id | version | tpr | ppr | eoi | ldr | svr
  | esr
  | icr | selfIpi
  | irr (word : Bits 3)
  | isr (word : Bits 3)
  | lvt (s : LvtSource)
  | lvtTimer | initialCount | currentCount | divConf | tscDeadline
  | none => anyWithin (bitsBelow 32)
  | some v => pure v
  | tmr (word : Bits 3)
  ⟨(reg.implemented ·), fun _ => reg.read, reg.write, reg.needsX2Mode, reg.afterWrite⟩
(SDM 3A 13.8.3.1, against APM 2 16.6.4). -/
-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-! The registers of the interrupt controller. SDM 3A 13.12.1, APM 2 16.11. -/
/-- A constant that the platform holds; otherwise any value. -/
/-- A doubtful bit faults, is kept or is dropped. -/
/-- A message that the sender does not take itself may be reported as not accepted. -/
/-- A write shows the new errors. Some may be untracked: AMD's refused messages and bad addresses,
/-- An illegal vector may have come from the timer, or for a disabled controller. -/
/-- Bits that the processor's manual reserves in one place, or only for some models. -/
/-- Disabling completes a timer interrupt on its way (SDM 3A 13.4.7.2), which AMD may drop.
/-- Disabling masks the timer and every source. -/
/-- If the task priority's class equals the class in service, the low half is usually zero
/-- Numbers in range, except AMD's 809H and 840H to 84FH. APM 2 16.11.1 lists those, apart from 843H
/-- On AMD an untracked error may follow and use up the error interrupt, which counts as a
/-- On AMD later loads stay behind the read, except perhaps under a hypervisor. -/
/-- Record it before a write that may mask the timer or enable the controller. -/
/-- The bits a write may set, or `none` if the register is read-only. -/
/-- The higher of the task priority and the class in service. SDM 3A 13.8.3.1, APM 2 16.6.4. -/
/-- The numbers from 800H to 8FFH. -/
/-- The usual address. Bit 11 says that the controller is on. -/
/-- TPR may read as anything after MOV to CR8, whose old value and arrival are untracked. -/
/-- Vector, modes and status (0 to 12), level and trigger, shorthand, and destination. -/
/-- x2APIC mode is left only by turning the controller off. That, and moving it, are not
@[expose] public section
and missed illegal vectors. SDM 3A 13.5.3, APM 2 16.4.6. -/
Bit 24 of the version offers EOI-broadcast suppression; without it AMD may drop the request. -/
def afterWrite : ApicMsr → Sem Unit
def assign (a : Apic) (v : Bits 64) : ApicMsr → Sem Unit
def baseBits (bootstrap x2Mode : Bool) : Bits 64 :=
def doubtful (c : CpuModel) : ApicMsr → Bits 64
def expectErrors : Sem Unit := do
def icrBits : Bits 64 := bitsBelow 13 ||| bitsAt [14, 15, 18, 19] ||| high32
def implemented (c : CpuModel) : ApicMsr → Bool
def inRange (index : Bits 32) : Bool := index >>> 8 == 8#32
def keptOf (v bits : Bits 64) : Sem (Bits 64) :=
def missedIllegal (a : Apic) : Bool :=
def needsX2Mode : ApicMsr → Bool
def noteMissed (a : Apic) : Sem Unit :=
def ofIndex (index : Bits 32) : Option ApicMsr :=
def processorPriority (task : Bits 8) (busy : Bits 4) : Bits 8 :=
def read (reg : ApicMsr) : Sem (Bits 64) := do
def readPpr (a : Apic) : Sem (Bits 64) := do
def readTpr (a : Apic) : Sem (Bits 8) := do
def readVersion : Sem (Bits 64) := do
def reserved (c : CpuModel) (index : Bits 32) : Bool :=
def setSvr (v : Bits 64) (a : Apic) : Apic :=
def softwareEnabled (v : Bits 64) : Bool := v.bit 8
def spec (reg : ApicMsr) : MsrSpec :=
def suppressesEoi (v : Bits 64) : Bool := v.bit 12
def svrBits (a : Apic) : Bits 64 :=
def writable (c : CpuModel) (reg : ApicMsr) : Option (Bits 64) :=
def write (reg : ApicMsr) (v : Bits 64) : Sem Unit := do
def writeBase (a : Apic) (v : Bits 64) : Sem Unit := do
def writeEsr (a : Apic) : Sem Unit := do
def writeIcr (a : Apic) (v : Bits 64) : Sem Unit := do
def writeSvr (v : Bits 64) : Sem Unit := do
device's. APM 2 16.4.6. -/
end ApicMsr
end X86.Insn
inductive ApicMsr
modelled. AMD calls BSP read-only. SDM 3A 13.4.4 and 13.12.5, APM 2 16.9. -/
module
namespace ApicMsr
namespace X86.Insn
open Lvt (setCountdown basicBits modeBits pinBits)
open Sem
public import X86.Msr.Lvt
public import X86.Msr.MsrSpec
to 847H. Named registers are found by `ofIndex` first. -/
