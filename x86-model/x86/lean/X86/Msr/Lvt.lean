
























    (maybe (Icr.report .receivedIllegal))
    .counting periodic initial (if current == 1#32 then Bits.allOnes 32 else current)
    [(12, a.timerPending.isSome), (16, a.timer.masked), (17, periodic), (18, isDeadline)]
    anyOf ((← anyWithin (bitsBelow 32)).setBit 31 true) [0#64, 2#64]
    else pure (Bits.zext 64 initial)
    Icr.post .timer (.one (← cpu).apicId)
    if initial == 0#32 && (← cpu).has .tscDeadline then anyWithin (bitsBelow 32)
    if toDeadline then .deadline 0#64 else .counting periodic initial current
    let alarm := a.timerPending.map fun old => if follows then entry.vector else old
    writeApic fun a => { a.admitTimer with timerPending := some t.vector }
    { a with timer.vector := entry.vector, timerPending := alarm.filter legalVector }
  Bits.ofFlags 64 [(12, true), (14, s == .lint0 || s == .lint1), (16, s == .counters)]
  Bits.zext 64 a.timer.vector ||| Bits.ofFlags 64
  checkVector v
  checkVector v
  else pure (if idle then 0#64 else Bits.zext 64 (current + Bits.ofBool 32 over))
  if ← showsIf .lastCountFree (current == 1#32) then do
  let armed := (setDeadline time t.countdown).hasDeadline
  let defined := (.fixed :: .smi :: .nmi :: extraModes (← cpu) s).contains entry.mode
  let early ← if ← showsIf .deadlineWriteInterrupts armed then anyUpTo (time.toNat - 1) else pure 0
  let entry := a.lvt.get s
  let entry := LvtEntry.ofBits v
  let entry := maskIf (!(← ask .readApic).enabled) (.ofBits v)
  let follows ← anyBool
  let idle ← anyBoolIf (periodic && current == initial)
  let lost ← losesMask s
  let over ← anyBoolIf ((← quirk .amdApic) && current == initial && current != 0#32)
  let periodic := v.bit 17
  let seen := { entry with masked := entry.masked && !lost }
  let t := (← ask .readApic).timer
  let tscDeadline := v.bit 18
  mayGpIf (!defined)
  pure (seen.toBits ||| (← anyWithin (statusBits s)))
  setCountdown (changeMode periodic tscDeadline)
  setCountdown (setDeadline (time - Bits.ofNat 64 early))
  stuckUnless ((entry.masked && !(← losesMask s)) || (defined && entry.mode != .smi))
  stuckUnless (entry.masked || s != .error || entry.mode != .fixed || legalVector entry.vector)
  stuckUnless (entry.mode == .fixed && !(periodic && tscDeadline))
  when (DeliveryMode.of v == .fixed && !legalVector (v.slice 0 8))
  whenShown .lastCountFree (setCountdown underflow)
  whenShownIf .deadlineWriteInterrupts (armed && !t.masked && legalVector t.vector) do
  writeApic fun a =>
  writeApic fun a => { a with divider := v }
  writeApic fun a => { a with lvt := a.lvt.set s entry }
  writeApic fun a => { a with timer.countdown := f a.timer.countdown }
  writeApic fun a => { a with timer.masked := entry.masked || !a.enabled }
  writeApic fun a => { a with timerEarly := Bits.ofNat 64 early }
  | .counting _ initial _ => do
  | .counting _ initial current =>
  | .counting periodic _ _ => .counting periodic n n
  | .counting periodic initial current =>
  | .deadline _ => .deadline time
  | .deadline _ => anyWithin (bitsBelow 32)
  | .deadline time => if toDeadline then .deadline time else .counting periodic 0#32 0#32
  | .extended _ => [.extInt]
  | .lint0 | .lint1 => if c.hasQuirk .amdApic then [.extInt] else [.init, .extInt]
  | _ => []
  | c => c
  | c => c
  | c => c
-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-! The timer and the other local sources of interrupts. SDM 3A 13.5, APM 2 16.4. -/
/-- A count in its last step wraps to the largest value. -/
/-- A count may be seen at zero before it reloads. On AMD the initial value may read as one more,
/-- An illegal vector for errors is not modelled. -/
/-- An interrupt on its way may take the new vector, and is then lost if that is illegal. The vector
/-- Bit 12 reports whether an interrupt is on its way. -/
/-- Deadline mode may leave any initial count behind, so a zero count reads as anything. -/
/-- Entering or leaving deadline mode disarms the timer. -/
/-- Every entry has a vector, a status bit (12) and a mask (16). -/
/-- Polarity (13), a second status bit (14) and trigger (15). -/
/-- The bits a source sets by itself. The counters mask themselves. -/
/-- The timer may raise an extra interrupt, which leaves the deadline set, or be due early. -/
/-- When the mask was lost is not tracked. -/
/-- Writing an illegal vector may be an error, even if the source is masked. -/
@[expose] public section
acts first, then the mask, then the mode. -/
against APM 2 16.4.1. -/
def basicBits : Bits 64 := 0x110FF#64
def changeMode (periodic toDeadline : Bool) : Countdown → Countdown
def checkVector (v : Bits 64) : Sem Unit :=
def extraModes (c : CpuModel) : LvtSource → List DeliveryMode
def losesMask (s : LvtSource) : Sem Bool := showsIf .pinsLoseMask (s == .lint0 || s == .lint1)
def maskIf (off : Bool) (e : LvtEntry) : LvtEntry := { e with masked := e.masked || off }
def modeBits : Bits 64 := 0x700#64
def pinBits : Bits 64 := 0xE000#64
def read (a : Apic) (s : LvtSource) : Sem (Bits 64) := do
def readCount (periodic : Bool) (initial current : Bits 32) : Sem (Bits 64) := do
def readInitial : Countdown → Sem (Bits 64)
def setCountdown (f : Countdown → Countdown) : Sem Unit :=
def setDeadline (time : Bits 64) : Countdown → Countdown
def startCount (n : Bits 32) : Countdown → Countdown
def statusBits (s : LvtSource) : Bits 64 :=
def timerBits (a : Apic) (periodic isDeadline : Bool) : Bits 64 :=
def underflow : Countdown → Countdown
def write (v : Bits 64) (s : LvtSource) : Sem Unit := do
def writeDeadline (time : Bits 64) : Sem Unit := do
def writeDivider (v : Bits 4) : Sem Unit := do
def writeTimer (v : Bits 64) : Sem Unit := do
end Lvt
end X86.Insn
module
namespace Lvt
namespace X86.Insn
open Sem
public import X86.Msr.Icr
public import X86.Msr.Masks
