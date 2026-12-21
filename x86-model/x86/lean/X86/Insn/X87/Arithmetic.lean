-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
module

public import X86.Arith.Series
public import X86.Insn.X87.Stack

/-! Arithmetic, comparison and transcendental functions on the x87 stack. -/

@[expose] public section
namespace X86
open Insn Sem
open Extended (one indefinite)

namespace Insn

def X87Op.exact (mode : RoundMode) (a b : FloatValue) : X87Op → ExactResult
  | .fadd => Ieee.add mode a b
  | .fmul => Ieee.mul Extended.format a b
  | .fsub => Ieee.sub mode a b
  | .fsubr => Ieee.sub mode b a
  | .fdiv => Ieee.div Extended.format a b
  | .fdivr => Ieee.div Extended.format b a

/-- Combine a register with `src`. -/
def computeInto (dst : StackPos) (c : X87Control) (op : FloatValue → FloatValue → Sem ExactResult)
    (src : X87Value) : Sem Unit := do
  writeSt dst (← (← compute c op (← valueSt dst) src).report)

def X87Op.run (op : X87Op) (dst : StackPos) (src : X87Value) : Sem Unit := do
  let c ← chosenPrecision
  computeInto dst c (fun a b => pure (op.exact c.mode a b)) src

def changeSign (f : Bool → Bool) : Sem Unit := do
  writeSt st0 (((← readSt st0).map fun x => x.setBit Extended.signBit (f x.msb)).getD indefinite)

def roundToWhole (v : FloatValue) : Sem ExactResult := do
  let whole := Ieee.roundToMultiple (← x87).control.mode one v
  recordX87Exceptions (Ieee.raisedIf (Ieee.compare whole v != .equal) .inexact)
  setC1 (Extended.exceeds whole (Ieee.exactly v))
  pure (Ieee.exactly whole)

/-- Combine the top two registers. A `neutral` second operand leaves a number as it is. -/
def adjustTop (neutral : X87Value → Bool) (op : FloatValue → FloatValue → Sem ExactResult) :
    Sem Unit := do
  let y ← valueSt st1
  let c ← fullPrecision
  let spared := neutral y && !c.masked.get .underflow && (← quirk .identityNeverUnderflows)
  let quiet ← usuallyIf .identityUnderflows true spared
  computeInto st0 (if quiet then { c with masked := c.masked.set .underflow true } else c) op y

def FpremOp.mode : FpremOp → RoundMode
  | .fprem => .towardZero
  | .fprem1 => .nearest

def setQuotientBits (q : Bits 3) : Sem Unit :=
  setX87Status fun s => { s with c0 := q.bit 2, c3 := q.bit 1, c1 := q.bit 0 }

/-- One step toward the remainder of numbers whose exponents are `gap` apart. It leaves the low
three bits of the quotient for the last step. SDM 3B 25.18.7.4. -/
def partialRemainder (u v gap : Nat) : Sem Nat := do
  let extra ← if ← quirk .fixedPartialRemainder then pure (Bits.ofNat 5 gap)
    else do pure ((← undefinedResult .remainderStep 5) [gap])
  setQuotientBits (← if ← shows .partialQuotientFree then anyBits 3 else pure 0#3)
  setC2 true
  pure (u % (v * 2 ^ max 3 (gap - 32 - extra.toNat)))

def FpremOp.remainder (op : FpremOp) : FloatValue → FloatValue → Sem ExactResult
  | .finite s u, .finite _ v =>
    let gap := Nat.log2 u - Nat.log2 v
    let q := Ieee.roundDiv op.mode false u v
    if v == 0 then pure .invalid
    else if 64 ≤ᵇ gap then do pure (.ratio s (← partialRemainder u v gap) 1)
    else do
      setQuotientBits (Bits.ofNat 3 q)
      pure (.ratio (s != (u <ᵇ q * v)) (Extended.distance u (q * v)) 1)
  | .finite s u, _ => do
    setQuotientBits 0#3
    pure (.ratio s u 1)
  | _, _ => pure .invalid

/-! ## Comparison -/

def CompareKind.rejects (kind : CompareKind) : X87Value → Bool
  | .number _ _ => false
  | .nan x => kind.invalidOn (.nan !x.bit Extended.quietBit)
  | .unsupported => true

def CompareKind.order (kind : CompareKind) : X87Value → X87Value → Sem FloatOrder
  | .number a d, .number b e => do
    recordX87Exceptions (Ieee.raisedIf (d || e) .denormal)
    pure (Ieee.compare a b)
  | x, y => do
    recordX87Exceptions (Ieee.raisedIf (kind.rejects x || kind.rejects y) .invalid)
    pure .unordered

/-- A stopped comparison still reports its outcome, except under `stoppedCompareSilent`. -/
def compareTop (kind : CompareKind) (src : Sem X87Value) (pops : Sem Unit)
    (report : (equal unordered less : Bool) → Sem Unit) : Sem Unit := do
  let order ← stoppable operandStops do
    let order ← kind.order (← valueSt st0) (← src)
    pops
    pure order
  let unordered := order == .unordered
  unlessShownIf .stoppedCompareSilent (← x87).pending
    (report (unordered || order == .equal) unordered (unordered || order == .less))

def setCodes (c3 c2 c0 : Bool) : Sem Unit :=
  setX87Status fun s => { s with c3 := c3, c2 := c2, c0 := c0 }

/-- C3, C2 and C0 as a number. -/
def X87Value.classCode : X87Value → Bits 3
  | .unsupported => 0#3
  | .nan _ => 1#3
  | .number (.finite _ u) denormal => if denormal then 6#3 else if u == 0 then 4#3 else 2#3
  | .number _ _ => 3#3

def execFxam : Sem Unit := do
  let f ← x87
  let code := if f.holds st0 then (Extended.unpack (f.st st0)).classCode else 5#3
  setCodes (code.bit 2) (code.bit 1) (code.bit 0)
  setC1 (f.st st0).msb

