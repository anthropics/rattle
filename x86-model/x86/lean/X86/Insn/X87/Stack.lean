
































      (setX87Status fun s => { s with stackFault := f.status.stackFault, c1 := f.status.c1 })
    pure (Extended.round c (Ieee.raisedIf (d || e) .denormal) (← op a b))
    pure { c with precision := ← anyBits 2 }
    recordX87Exceptions (stops.filter f.status.raised.get)
    setX87 fun _ => old
    when (f.stopped [.invalid])
    X87Value → X87Value → Sem (Rounded 80)
    { f with reg := f.reg.set (f.physical i) x, inUse := f.inUse.set (f.physical i) true }
  (← compute (← fullPrecision) (fun a _ => pure (op a)) x x).report
  else pure c
  freeSt st0
  if ← showsIf .reservedPrecision (c.precision == 1#2) then do
  let c := (← x87).control
  let earlier := (← x87).status.raised
  let f ← x87
  let f ← x87
  let full := (← x87).holds st7
  let old ← x87
  let result ← m
  let x ← anyBits 2
  let x ← operand
  m
  moveTop (-1#3)
  moveTop 1#3
  pure (((← readSt i).map Extended.unpack).getD .unsupported)
  pure (if f.holds i then some (f.st i) else none)
  pure (if full then missing else x)
  pure r.value
  pure result
  recordX87Exceptions (FloatException.all.filter earlier.get)
  recordX87Exceptions [.invalid]
  recordX87Exceptions r.raised
  setC1 (← anyBool)
  setC2 (← anyBool)
  setX87 fun f =>
  setX87 fun f => { f with inUse := f.inUse.set (f.physical i) false }
  setX87 fun s => { s with status := f s.status }
  setX87Status fun s => { s with c3 := x.bit 1, c0 := x.bit 0 }
  setX87Status fun s => { s with raised := s.raised.adding es }
  setX87Status fun s => { s with raised := Table.const false }
  setX87Status fun s => { s with stackFault := true, c1 := overflow }
  undefineC3C0
  undefineC3C2C0
  when (!f.holds i) (recordStackFault false)
  when (f.stopped stops) do
  when full (recordStackFault true)
  when r.up (setC1 true)
  writeSt st0 x
  | .keep => pure ()
  | .number a d, .number b e => do
  | .pop => popSt
  | x, y => pure (Extended.propagate x y)
-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-! The register stack and the status word. An instruction runs as if every exception were masked.
/-- `m` sees only the exceptions it raises, so one that is being ignored does not stop it. -/
/-- `none` after a stack underflow. -/
/-- Apply `op` to numbers and round the result. -/
/-- If one of `stops` is unmasked and raised, only those exceptions and a stack fault remain. -/
/-- The control word as seen by instructions that ignore precision control. -/
/-- The control word as seen by instructions that obey precision control. -/
/-- The operand of an instruction that pushes, or `missing` after a stack overflow. -/
@[expose] public section
def beforePush {α : Type} (missing : α) (operand : Sem α) : Sem α := do
def chosenPrecision : Sem X87Control := do
def compute (c : X87Control) (op : FloatValue → FloatValue → Sem ExactResult) :
def computeOne (op : FloatValue → ExactResult) (x : X87Value) : Sem (Bits 80) := do
def copySt (i : StackPos) : Sem (Bits 80) := do return (← readSt i).getD Extended.indefinite
def freeSt (i : StackPos) : Sem Unit :=
def fullPrecision : Sem X87Control := do return { (← x87).control with precision := 3#2 }
def moveTop (delta : Bits 3) : Sem Unit := setX87Status fun s => { s with top := s.top + delta }
def operandStops : List FloatException := [.invalid, .denormal, .zeroDivide]
def Pop.run : Pop → Sem Unit
def popSt : Sem Unit := do
def pushSt (x : Bits 80) : Sem Unit := do
def readSt (i : StackPos) : Sem (Option (Bits 80)) := do
def recordStackFault (overflow : Bool) : Sem Unit := do
def recordX87Exceptions (es : List FloatException) : Sem Unit :=
def Rounded.report {n : Nat} (r : Rounded n) : Sem (Bits n) := do
def setC1 (b : Bool) : Sem Unit := setX87Status fun s => { s with c1 := b }
def setC2 (b : Bool) : Sem Unit := setX87Status fun s => { s with c2 := b }
def setX87 (f : X87 → X87) : Sem Unit := modifyRegs fun r => { r with x87 := f r.x87 }
def setX87Status (f : X87Status → X87Status) : Sem Unit :=
def stoppable {α : Type} (stops : List FloatException) (m : Sem α) : Sem α := do
def storeStops : List FloatException := [.invalid, .overflow, .underflow]
def undefineAllCodes : Sem Unit := do
def undefineC3C0 : Sem Unit := do
def undefineC3C2C0 : Sem Unit := do
def valueSt (i : StackPos) : Sem X87Value := do
def withOwnExceptions (m : Sem Unit) : Sem Unit := do
def writeSt (i : StackPos) (x : Bits 80) : Sem Unit :=
def x87 : Sem X87 := do return (← regs).x87
end X86.Insn
for a later instruction. SDM 1 8.5 and 8.6, APM 1 6.8. -/
If one that stops it turns out to be unmasked, `stoppable` undoes the work. The fault itself waits
module
namespace X86.Insn
open Sem
public import X86.Arith.Extended
public import X86.Insn.Simd.FloatEnv
public import X86.Syntax.X87Instr
