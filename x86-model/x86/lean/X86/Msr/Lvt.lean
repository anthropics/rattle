-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
module

public import X86.Msr.Icr
public import X86.Msr.Masks

/-! The timer and the other local sources of interrupts. SDM 3A 13.5, APM 2 16.4. -/

@[expose] public section
namespace X86.Insn
open Sem
namespace Lvt

/-- Every entry has a vector, a status bit (12) and a mask (16). -/
def basicBits : Bits 64 := 0x110FF#64

def modeBits : Bits 64 := 0x700#64

/-- Polarity (13), a second status bit (14) and trigger (15). -/
def pinBits : Bits 64 := 0xE000#64

/-- Writing an illegal vector may be an error, even if the source is masked. -/
def checkVector (v : Bits 64) : Sem Unit :=
  when (DeliveryMode.of v == .fixed && !legalVector (v.slice 0 8))
    (maybe (Icr.report .receivedIllegal))

def setCountdown (f : Countdown → Countdown) : Sem Unit :=
  writeApic fun a => { a with timer.countdown := f a.timer.countdown }

/-- Entering or leaving deadline mode disarms the timer. -/
def changeMode (periodic toDeadline : Bool) : Countdown → Countdown
  | .counting _ initial current =>
    if toDeadline then .deadline 0#64 else .counting periodic initial current
  | .deadline time => if toDeadline then .deadline time else .counting periodic 0#32 0#32

/-- An interrupt on its way may take the new vector, and is then lost if that is illegal. The vector
acts first, then the mask, then the mode. -/
def writeTimer (v : Bits 64) : Sem Unit := do
  let entry := LvtEntry.ofBits v
  let periodic := v.bit 17
  let tscDeadline := v.bit 18
  stuckUnless (entry.mode == .fixed && !(periodic && tscDeadline))
  let follows ← anyBool
  writeApic fun a =>
    let alarm := a.timerPending.map fun old => if follows then entry.vector else old
    { a with timer.vector := entry.vector, timerPending := alarm.filter legalVector }
  writeApic fun a => { a with timer.masked := entry.masked || !a.enabled }
  setCountdown (changeMode periodic tscDeadline)
  checkVector v

/-- Bit 12 reports whether an interrupt is on its way. -/
def timerBits (a : Apic) (periodic isDeadline : Bool) : Bits 64 :=
  Bits.zext 64 a.timer.vector ||| Bits.ofFlags 64
    [(12, a.timerPending.isSome), (16, a.timer.masked), (17, periodic), (18, isDeadline)]

def startCount (n : Bits 32) : Countdown → Countdown
  | .counting periodic _ _ => .counting periodic n n
  | c => c

def setDeadline (time : Bits 64) : Countdown → Countdown
  | .deadline _ => .deadline time
  | c => c

/-- The timer may raise an extra interrupt, which leaves the deadline set, or be due early. -/
def writeDeadline (time : Bits 64) : Sem Unit := do
  let t := (← ask .readApic).timer
