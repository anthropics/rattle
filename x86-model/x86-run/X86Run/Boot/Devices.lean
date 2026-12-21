-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import X86Run.Boot.Board

/-! The devices, all behind ports: as much of an 8259 interrupt controller, an 8254 timer and a
16550 serial port as Linux uses. They are not part of the model. -/
namespace X86.Boot

structure Controller where
  (serving base : Nat := 0)
  mask : Nat := 0xFF
  /-- How many bytes of the setup are still to come. -/
  setup : Nat := 0

/-- A channel counts down from `count`, which was written at time `start`. -/
structure Channel where
  (count start latch : Nat := 0)
  (periodic high : Bool := false)
  due : Option Nat := none

structure Serial where
  regs : Array Nat := .replicate 10 0
  /-- The interrupt for an empty transmitter is due. -/
  sent : Bool := false
  input : List UInt8 := []
  /-- All that was sent, newest first. `written` is its length. -/
  output : List UInt8 := []
  written : Nat := 0

structure Devices where
  controller : Controller := {}
  (timer speaker : Channel := {})
  ticked : Bool := false
  serial : Serial := {}

namespace Controller
variable (c : Controller)

def command (v : Nat) : Controller :=
  if v.testBit 4 then { mask := 0, setup := 3 }
  else if v / 32 == 3 then { c with serving := c.serving &&& (0xFF ^^^ 1 <<< (v % 8)) }
  else if v == 0x20 then { c with serving := c.serving &&& (c.serving - 1) }
  else c

def data (v : Nat) : Controller :=
  if c.setup == 0 then { c with mask := v }
  else { c with base := if c.setup == 3 then v else c.base, setup := c.setup - 1 }

/-- The line is unmasked, and neither it nor a lower one is in service. -/
def admits (line : Nat) : Bool :=
  c.setup == 0 && !c.mask.testBit line && c.serving % 2 ^ (line + 1) == 0

end Controller

namespace Channel
variable (c : Channel) (now : Nat)

/-- Clock ticks in one count. -/
def period : Nat := hertz / 1193182

def value : Nat :=
  let counted := (now - c.start) / period
  if c.periodic then c.count - counted % c.count else (c.count + 0xFFFF * counted) % 0x10000

def command (v : Nat) : Channel :=
  if v / 16 % 4 == 0 then c else { c with periodic := v.testBit 2, high := false, due := none }

def read : Nat × Channel :=
  if c.high then (c.latch / 256, { c with high := false })
  else (c.value now % 256, { c with high := true, latch := c.value now })

def write (v : Nat) : Channel :=
  if !c.high then { c with high := true, latch := v } else
  let count := c.latch + 256 * v
  let count := if count == 0 then 0x10000 else count
  { c with high := false, count, start := now, due := now + count * period }

def expired : Bool := c.due.any (· ≤ now)

def reload : Channel :=
  let length := c.count * period
  { c with due := if c.periodic then now + length - (now - c.start) % length else none }

end Channel
