-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
module

public import X86.Insn.Simd.FloatEnv
public import X86.Arith.Extended
public import X86.Syntax.X87Instr

/-! The register stack and the status word. An instruction runs as if every exception were masked.
If one that stops it turns out to be unmasked, `stoppable` undoes the work. The fault itself waits
for a later instruction. SDM 1 8.5 and 8.6, APM 1 6.8. -/

@[expose] public section
namespace X86.Insn
open Sem

def x87 : Sem X87 := do return (← regs).x87

def setX87 (f : X87 → X87) : Sem Unit := modifyRegs fun r => { r with x87 := f r.x87 }

def setX87Status (f : X87Status → X87Status) : Sem Unit :=
  setX87 fun s => { s with status := f s.status }

def setC1 (b : Bool) : Sem Unit := setX87Status fun s => { s with c1 := b }

def setC2 (b : Bool) : Sem Unit := setX87Status fun s => { s with c2 := b }

def undefineC3C0 : Sem Unit := do
  let x ← anyBits 2
  setX87Status fun s => { s with c3 := x.bit 1, c0 := x.bit 0 }

def undefineC3C2C0 : Sem Unit := do
  undefineC3C0
  setC2 (← anyBool)

def undefineAllCodes : Sem Unit := do
  undefineC3C2C0
  setC1 (← anyBool)

def recordX87Exceptions (es : List FloatException) : Sem Unit :=
  setX87Status fun s => { s with raised := s.raised.adding es }

def Rounded.report {n : Nat} (r : Rounded n) : Sem (Bits n) := do
  recordX87Exceptions r.raised
  when r.up (setC1 true)
  pure r.value

def recordStackFault (overflow : Bool) : Sem Unit := do
  recordX87Exceptions [.invalid]
  setX87Status fun s => { s with stackFault := true, c1 := overflow }

/-- `none` after a stack underflow. -/
def readSt (i : StackPos) : Sem (Option (Bits 80)) := do
  let f ← x87
  when (!f.holds i) (recordStackFault false)
  pure (if f.holds i then some (f.st i) else none)

def copySt (i : StackPos) : Sem (Bits 80) := do return (← readSt i).getD Extended.indefinite

def valueSt (i : StackPos) : Sem X87Value := do
  pure (((← readSt i).map Extended.unpack).getD .unsupported)

def writeSt (i : StackPos) (x : Bits 80) : Sem Unit :=
  setX87 fun f =>
    { f with reg := f.reg.set (f.physical i) x, inUse := f.inUse.set (f.physical i) true }

def freeSt (i : StackPos) : Sem Unit :=
