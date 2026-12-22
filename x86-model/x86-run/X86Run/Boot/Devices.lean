


































    (d.serial.listens && d.controller.admits 4)
    (v + (byte % 256) <<< (8 * k), d)
    if port / 8 != 0x3F8 / 8 then (0xFF, d) else
    let (byte, d) := d.readByte now (port.number.toNat + k)
    let (v, serial) := d.serial.read (port % 8); (v, { d with serial })
    match v / 64 with
    | 0 => { d with timer := d.timer.command v }
    | 2 => { d with speaker := d.speaker.command v }
    | _ => d
  (count start latch : Nat := 0)
  (periodic high : Bool := false)
  (serving base : Nat := 0)
  (timer speaker : Channel := {})
  /-- All that was sent, newest first. `written` is its length. -/
  /-- How many bytes of the setup are still to come. -/
  /-- The interrupt for an empty transmitter is due. -/
  c.setup == 0 && !c.mask.testBit line && c.serving % 2 ^ (line + 1) == 0
  controller : Controller := {}
  d.acknowledge.isSome || (d.timer.due.isSome && d.controller.admits 0) ||
  due : Option Nat := none
  else (c.value now % 256, { c with high := true, latch := c.value now })
  else c
  else if v / 32 == 3 then { c with serving := c.serving &&& (0xFF ^^^ 1 <<< (v % 8)) }
  else if v == 0x20 then { c with serving := c.serving &&& (c.serving - 1) }
  else { c with base := if c.setup == 3 then v else c.base, setup := c.setup - 1 }
  if !c.high then { c with high := true, latch := v } else
  if c.high then (c.latch / 256, { c with high := false })
  if c.periodic then c.count - counted % c.count else (c.count + 0xFFFF * counted) % 0x10000
  if c.setup == 0 then { c with mask := v }
  if d.timer.expired now then { d with ticked := true, timer := d.timer.reload now } else d
  if s.listens && !s.input.isEmpty then 4 else if s.regs[1]!.testBit 1 && s.sent then 2 else 1
  if v / 16 % 4 == 0 then c else { c with periodic := v.testBit 2, high := false, due := none }
  if v.testBit 4 then { mask := 0, setup := 3 }
  input : List UInt8 := []
  let (line, _) ← [(0, d.ticked), (4, d.serial.cause != 1)].find? fun x => x.2 && c.admits x.1
  let c := d.controller
  let count := c.latch + 256 * v
  let count := if count == 0 then 0x10000 else count
  let counted := (now - c.start) / period
  let length := c.count * period
  let ticked := d.ticked && line != 0
  mask : Nat := 0xFF
  match s.select reg with
  match s.select reg with
  output : List UInt8 := []
  port.width.size.bytes.fold (init := (0, d)) fun k _ (v, d) =>
  pure (c.base + line, { d with controller.serving := c.serving ||| 1 <<< line, ticked })
  regs : Array Nat := .replicate 10 0
  sent : Bool := false
  serial : Serial := {}
  setup : Nat := 0
  ticked : Bool := false
  v.toBytes.zipIdx.foldl (fun d (byte, k) => d.writeByte now byte.toNat (port.number.toNat + k)) d
  written : Nat := 0
  { c with due := if c.periodic then now + length - (now - c.start) % length else none }
  { c with high := false, count, start := now, due := now + count * period }
  | 0 => ((s.input.headD 0).toNat, { s with input := s.input.tail })
  | 0 => { s with output := v.toUInt8 :: s.output, written := s.written + 1, sent := true }
  | 0x20 => (d.controller.serving, d)
  | 0x20 => { d with controller := d.controller.command v }
  | 0x21 => (d.controller.mask, d)
  | 0x21 => { d with controller := d.controller.data v }
  | 0x40 => let (v, timer) := d.timer.read now; (v, { d with timer })
  | 0x40 => { d with timer := d.timer.write now v }
  | 0x42 => let (v, speaker) := d.speaker.read now; (v, { d with speaker })
  | 0x42 => { d with speaker := d.speaker.write now v }
  | 0x43 =>
  | 0x61 => (if d.speaker.expired now then 0x20 else 0, d)
  | 0x71 => (1, d)
  | 1 => { s with regs := s.regs.set! 1 (v % 16), sent := true }
  | 2 => (s.cause + s.regs[2]! % 2 * 0xC0, { s with sent := s.sent && s.cause != 2 })
  | 5 => (if s.input.isEmpty then 0x60 else 0x61, s)
  | 6 => (0xB0, s)
  | port =>
  | port => if port / 8 == 0x3F8 / 8 then { d with serial := d.serial.write (port % 8) v } else d
  | reg => (s.regs[reg]!, s)
  | reg => { s with regs := s.regs.set! reg v }
-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-! The devices, all behind ports: as much of an 8259 interrupt controller, an 8254 timer and a
/-- 4 for input, 2 for room to send, 1 for no interrupt. -/
/-- A channel counts down from `count`, which was written at time `start`. -/
/-- A wide access reaches neighbouring ports, a byte each. -/
/-- An interrupt is due, or the timer or typed input may bring one while no processor runs. -/
/-- Clock ticks in one count. -/
/-- Port 20H always shows the lines in service, and 71H is a calendar clock that has stopped.
/-- The line is unmasked, and neither it nor a lower one is in service. -/
/-- The vector of the next interrupt. The timer has line 0 and the serial port line 4. -/
/-- With bit 7 of register 3 set, registers 0 and 1 are the baud divisor, kept as 8 and 9. -/
16550 serial port as Linux uses. They are not part of the model. -/
def acknowledge : Option (Nat × Devices) := do
def admits (line : Nat) : Bool :=
def cause : Nat :=
def command (v : Nat) : Channel :=
def command (v : Nat) : Controller :=
def data (v : Nat) : Controller :=
def expired : Bool := c.due.any (· ≤ now)
def listens : Bool := s.regs[1]!.testBit 0
def mayInterrupt : Bool :=
def period : Nat := hertz / 1193182
def read (port : Port) : Nat × Devices :=
def read (reg : Nat) : Nat × Serial :=
def read : Nat × Channel :=
def readByte : (port : Nat) → Nat × Devices
def reload : Channel :=
def select (reg : Nat) : Nat := if reg < 2 && s.regs[3]!.testBit 7 then reg + 8 else reg
def tick : Devices :=
def value : Nat :=
def write (port : Port) (v : port.Value) : Devices :=
def write (reg v : Nat) : Serial :=
def write (v : Nat) : Channel :=
def writeByte (v : Nat) : (port : Nat) → Devices
end Channel
end Controller
end Devices
end Serial
end X86.Boot
import X86Run.Boot.Board
namespace Channel
namespace Controller
namespace Devices
namespace Serial
namespace X86.Boot
Ports without a device read as ones. -/
structure Channel where
structure Controller where
structure Devices where
structure Serial where
variable (c : Channel) (now : Nat)
variable (c : Controller)
variable (d : Devices) (now : Nat)
variable (s : Serial)
