-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
module

public import X86.Msr.Lvt
public import X86.Msr.MsrSpec

/-! The registers of the interrupt controller. SDM 3A 13.12.1, APM 2 16.11. -/

@[expose] public section
namespace X86.Insn
open Sem

/-- The higher of the task priority and the class in service. SDM 3A 13.8.3.1, APM 2 16.6.4. -/
def processorPriority (task : Bits 8) (busy : Bits 4) : Bits 8 :=
  if Bits.ult (priorityClass task) busy then busy ++ 0#4 else task

inductive ApicMsr
  | base | id | version | tpr | ppr | eoi | ldr | svr
  | esr
  /-- One 32-bit word of a set of vectors. -/
  | isr (word : Bits 3)
  | tmr (word : Bits 3)
  | irr (word : Bits 3)
  | icr | selfIpi
  | lvt (s : LvtSource)
  | lvtTimer | initialCount | currentCount | divConf | tscDeadline

namespace ApicMsr
open Lvt (setCountdown basicBits modeBits pinBits)

def ofIndex (index : Bits 32) : Option ApicMsr :=
  let word := index.slice 0 3
  let blocks :=
    [(0x810#32, isr word), (0x818#32, .tmr word), (0x820#32, .irr word),
     (0x850#32, .lvt (.extended word))]
  let single :=
    [(0x1B#32, base), (0x6E0#32, .tscDeadline), (0x802#32, .id), (0x803#32, .version),
     (0x808#32, .tpr), (0x80A#32, .ppr), (0x80B#32, .eoi),
     (0x80D#32, .ldr), (0x80F#32, .svr), (0x828#32, .esr),
     (0x82F#32, .lvt .cmci), (0x830#32, .icr), (0x832#32, .lvtTimer),
     (0x833#32, .lvt .thermal), (0x834#32, .lvt .counters), (0x835#32, .lvt .lint0),
     (0x836#32, .lvt .lint1), (0x837#32, .lvt .error), (0x838#32, .initialCount),
     (0x839#32, .currentCount), (0x83E#32, .divConf), (0x83F#32, .selfIpi)]
  (blocks.lookup (index &&& ~~~7#32)).or (single.lookup index)

/-- The numbers from 800H to 8FFH. -/
def inRange (index : Bits 32) : Bool := index >>> 8 == 8#32

/-- Numbers in range, except AMD's 809H and 840H to 84FH. APM 2 16.11.1 lists those, apart from 843H
to 847H. Named registers are found by `ofIndex` first. -/
def reserved (c : CpuModel) (index : Bits 32) : Bool :=
  inRange index && !(c.hasQuirk .amdApic && (index == 0x809#32 || index >>> 4 == 0x84#32))

def implemented (c : CpuModel) : ApicMsr → Bool
  | .tscDeadline => c.has .tscDeadline
  | .lvt .cmci => !c.hasQuirk .amdApic && !c.lacksMsr 0x82F#32
  | .lvt (.extended n) => c.hasQuirk .amdApic && !c.lacksMsr (0x850#32 + Bits.zext 32 n)
  | _ => true

/-- A constant that the platform holds; otherwise any value. -/
def readVersion : Sem (Bits 64) := do
  match ← askPlatform (.readMsr 0x803#32) with
  | some v => pure v
  | none => anyWithin (bitsBelow 32)

/-- The usual address. Bit 11 says that the controller is on. -/
def baseBits (bootstrap x2Mode : Bool) : Bits 64 :=
  0xFEE00000#64 ||| Bits.ofFlags 64 [(8, bootstrap), (10, x2Mode), (11, true)]

/-- Vector, modes and status (0 to 12), level and trigger, shorthand, and destination. -/
def icrBits : Bits 64 := bitsBelow 13 ||| bitsAt [14, 15, 18, 19] ||| high32

def svrBits (a : Apic) : Bits 64 :=
  Bits.zext 64 a.spuriousVector |||
    Bits.ofFlags 64 [(8, a.enabled), (9, a.focusOff), (12, a.suppressEoiBroadcast)]

/-- TPR may read as anything after MOV to CR8, whose old value and arrival are untracked. -/
def readTpr (a : Apic) : Sem (Bits 8) := do
  if ← showsIf .tprReadPassesCr8 a.priorityMoved then anyBits 8
  else do pure ((← regs).cr8 ++ a.subPriority)

/-- If the task priority's class equals the class in service, the low half is usually zero
(SDM 3A 13.8.3.1, against APM 2 16.6.4). -/
def readPpr (a : Apic) : Sem (Bits 64) := do
  let seen ← readTpr a
  let task := priorityClass seen
  let top := priorityClass (a.isr.highest.getD 0#8)
  let kept ← if task == top then showsBare .apicCornersFree else pure true
  let low := if kept then seen.slice 0 4 else 0#4
  pure (Bits.zext 64 (processorPriority (task ++ low) top))

/-- On AMD later loads stay behind the read, except perhaps under a hypervisor. -/
def read (reg : ApicMsr) : Sem (Bits 64) := do
  let a ← ask .readApic
  let virtual ← anyBoolIf ((← cpu).has .hypervisor)
  when ((← quirk .amdApic) && !virtual) orderLoads
  match reg, a.timer.countdown with
  | .base, _ => pure (baseBits a.bsp a.x2Mode)
  | .id, _ => do return Bits.zext 64 (← cpu).apicId
  | .version, _ => readVersion
  | .tpr, _ => do return Bits.zext 64 (← readTpr a)
  | .ppr, _ => readPpr a
  | .ldr, _ => do return Bits.zext 64 (logicalId (← cpu).apicId)
  | .svr, _ => pure (svrBits a)
  | .esr, _ => pure (Bits.zext 64 a.esr)
  | .isr word, _ => pure (Bits.zext 64 (a.isr.lane 32 word.toNat))
  | .tmr word, _ => pure (Bits.zext 64 (a.tmr.lane 32 word.toNat))
  | .irr word, _ => pure (Bits.zext 64 (a.irr.lane 32 word.toNat))
  | .icr, _ => anyWithin icrBits
  | .lvt s, _ => Lvt.read a s
  | .lvtTimer, .counting periodic _ _ => pure (Lvt.timerBits a periodic false)
  | .lvtTimer, .deadline _ => pure (Lvt.timerBits a false true)
  | .initialCount, countdown => Lvt.readInitial countdown
  | .currentCount, .counting periodic initial now => Lvt.readCount periodic initial now
  | .tscDeadline, .deadline due => pure (if due == 0#64 then due else due + a.timerEarly)
  | .currentCount, _ | .tscDeadline, _ => pure 0#64
  | .divConf, _ => pure (Bits.zext 64 a.divider)
  | .eoi, _ | .selfIpi, _ => gp

/-- The bits a write may set, or `none` if the register is read-only. -/
def writable (c : CpuModel) (reg : ApicMsr) : Option (Bits 64) :=
  let amd := fun (bits : Bits 64) => if c.hasQuirk .amdApic then bits else 0#64
  match reg with
  | .base =>
    let unused := bitsBelow 8 ||| Bits.ofFlags 64 [(9, true), (10, !c.has .x2apic)]
    some ((bitsBelow c.physBits ||| amd (bitsBelow 52)) &&& ~~~unused)
  | .eoi | .esr => some 0#64
  | .tpr | .selfIpi => some (bitsBelow 8)
  | .svr => some (bitsBelow 10 ||| bitsAt [12])
  | .icr => some icrBits
  | .lvt .lint0 | .lvt .lint1 => some (basicBits ||| modeBits ||| pinBits)
  | .lvt .error => some (basicBits ||| amd modeBits)
