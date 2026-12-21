









































      pure (.ratio (s != (u <ᵇ q * v)) (Extended.distance u (q * v)) 1)
      setQuotientBits (Bits.ofNat 3 q)
    (op : FloatValue → FloatValue → ExactResult) (x y : X87Value) : Sem (Bits 80) := do
    (report (unordered || order == .equal) unordered (unordered || order == .less))
    (report : (equal unordered less : Bool) → Sem Unit) : Sem Unit := do
    (src : X87Value) : Sem Unit := do
    computeInto st1 (← fullPrecision) logarithmBeyond x
    else do
    else do computeInto st0 (← fullPrecision) (fun a _ => exponentialBeyond a) x
    else do pure ((← undefinedResult .remainderStep 5) [gap])
    else if 64 ≤ᵇ gap then do pure (.ratio s (← partialRemainder u v gap) 1)
    if v == 0 then pure .invalid
    if ← shows .outsideDomainFree then do writeSt st0 (← outOfDomain [.inexact])
    let bound ← f.bound c.mode b
    let exact := op a b
    let gap := Nat.log2 u - Nat.log2 v
    let near := fun (step : Bits 5) => Series.near c.mode bound slack step.toInt exact
    let order ← kind.order (← valueSt st0) (← src)
    let q := Ieee.roundDiv op.mode false u v
    pops
    popSt
    popSt
    pure (((near (answer.slice 0 5)).or (near 0#5)).getD exact)
    pure (.ratio s u 1)
    pure (Ieee.compare a b)
    pure .unordered
    pure order
    pushSt (← atMostOne .pairedCos Series.cos x)
    pushSt (← computeOne oneIfFinite x)
    recordX87Exceptions (Ieee.raisedIf (d || e) .denormal)
    recordX87Exceptions (Ieee.raisedIf (kind.rejects x || kind.rejects y) .invalid)
    Sem (Bits 80) :=
    Sem Unit := do
    setC2 true
    setQuotientBits 0#3
    whenShown .outsideDomainFree do setC1 (← anyBool)
    writeSt st0 (← approximatedOne .exp2m1 Series.f2xm1 x)
    writeSt st0 (← approximatedOne .tan Series.tan x)
    writeSt st0 (← atMostOne .pairedSin Series.sin x)
    writeSt st1 (← outOfDomain FloatException.all)
  computeInto dst c (fun a b => pure (op.exact c.mode a b)) src
  computeInto st0 (if quiet then { c with masked := c.masked.set .underflow true } else c) op y
  else approximatedTwo .log2p1 Series.fyl2xp1
  else do
  else if x.isInfinite || (negative && x.isBeyond (one ≤ᵇ ·)) then do
  else op.apply x
  if !(x.isInfinite || x.isBeyond (one <ᵇ ·)) then do
  if free then do
  if x.isBeyond (2 ^ 63 * one ≤ᵇ ·) then do
  if x.isZero then computeOne op x else approximated f [st0] (fun a _ => op a) x x
  let answer := (← cpu).result f 6 (c.toBits.toNat :: inputs.map fun i => (start.st i).toNat)
  let c ← chosenPrecision
  let c ← fullPrecision
  let c ← fullPrecision
  let code := if f.holds st0 then (Extended.unpack (f.st st0)).classCode else 5#3
  let extra ← if ← quirk .fixedPartialRemainder then pure (Bits.ofNat 5 gap)
  let f ← x87
  let free ← showsIf .outsideDomainFree (outside && (← x87).holds st1)
  let loose := f.isScaled factor && (← quirk .scaledLogarithmLoose)
  let negative := ((← x87).st st0).msb
  let order ← stoppable operandStops do
  let outside := x.isInfinite || x.isBeyond fun u => 2 * (one - u) * (one - u) <ᵇ one * one
  let pick := fun a b => do
  let quiet ← usuallyIf .identityUnderflows true spared
  let r ← compute c pick x y
  let slack := if ← follows .looseFunctions then none else some f.slack
  let spared := neutral y && !c.masked.get .underflow && (← quirk .identityNeverUnderflows)
  let start := (← startRegs).x87
  let unordered := order == .unordered
  let whole := Ieee.roundToMultiple (← x87).control.mode one v
  let x ← anyBits 80
  let x ← op.operand
  let x ← valueSt st0
  let x ← valueSt st0
  let y ← approximatedOne f op x
  let y ← valueSt st1
  popSt
  pure ((if loose then 27 else 20) + (if mode == .nearest then 0 else 10))
  pure (Ieee.exactly v)
  pure (Ieee.exactly whole)
  pure (if y.slice 64 15 == 0x3FFF#15 then y.splice 0 0#63 else y)
  pure (u % (v * 2 ^ max 3 (gap - 32 - extra.toNat)))
  pure x
  recordX87Exceptions (Ieee.raisedIf (Ieee.compare whole v != .equal) .inexact)
  recordX87Exceptions [.inexact]
  Rounded.report { r with up := r.up && answer.bit 5 }
  Sem.forM (fun e => maybe (recordX87Exceptions [e])) possible
  setC1 (Extended.exceeds whole (Ieee.exactly v))
  setC1 (f.st st0).msb
  setC1 (← anyBool)
  setC2 true
  setCodes (code.bit 2) (code.bit 1) (code.bit 0)
  setQuotientBits (← if ← shows .partialQuotientFree then anyBits 3 else pure 0#3)
  setX87Status fun s => { s with c0 := q.bit 2, c3 := q.bit 1, c1 := q.bit 0 }
  setX87Status fun s => { s with c3 := c3, c2 := c2, c0 := c0 }
  unlessShownIf .stoppedCompareSilent (← x87).pending
  writeSt dst (← (← compute c op (← valueSt dst) src).report)
  writeSt st0 (((← readSt st0).map fun x => x.setBit Extended.signBit (f x.msb)).getD indefinite)
  writeSt st1 (← approximated f [st0, st1] op (← valueSt st0) (← valueSt st1))
  | .fadd => Ieee.add mode a b
  | .fcos => do writeSt st0 (← atMostOne .cos Series.cos x)
  | .fdiv => Ieee.div Extended.format a b
  | .fdivr => Ieee.div Extended.format b a
  | .finite _ (.succ _), .finite s u => unusable (.finite s u)
  | .finite _ _ => .ratio false one 1
  | .finite s u, .finite _ v =>
  | .finite s u, _ => do
  | .fmul => Ieee.mul Extended.format a b
  | .fprem => .towardZero
  | .fprem1 => .nearest
  | .fptan => do
  | .fsin => do writeSt st0 (← atMostOne .sin Series.sin x)
  | .fsin | .fcos => valueSt st0
  | .fsincos => do
  | .fsincos | .fptan => beforePush .unsupported (valueSt st0)
  | .fsub => Ieee.sub mode a b
  | .fsubr => Ieee.sub mode b a
  | .infinity false => pure (.infinite false)
  | .infinity true => pure (.ratio true one 1)
  | .log2 | .log2p1 => factor != .finite false one
  | .log2 | .log2p1 | .exp2m1 => 14
  | .nan _ => 1#3
  | .nan x => kind.invalidOn (.nan !x.bit Extended.quietBit)
  | .number (.finite _ u) denormal => if denormal then 6#3 else if u == 0 then 4#3 else 2#3
  | .number _ _ => 3#3
  | .number _ _ => false
  | .number a d, .number b e => do
  | .unsupported => 0#3
  | .unsupported => true
  | _ => .invalid
  | _ => 7
  | _ => false
  | _, .infinity true => pure .invalid
  | _, _ => pure .invalid
  | v => unusable v
  | x, y => do
  | y, x => pure (Ieee.mul Extended.format y x)
-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-! ## Comparison -/
/-! ## Transcendental functions -/
/-! Arithmetic, comparison and transcendental functions on the x87 stack. -/
/-- A sine or cosine never exceeds one. -/
/-- A stopped comparison still reports its outcome, except under `stoppedCompareSilent`. -/
/-- Any result, for an operand outside the domain of an instruction. -/
/-- C3, C2 and C0 as a number. -/
/-- Chips err by less than this many parts in 2 ^ 68 before they round. -/
/-- Chips return a finite operand that they cannot use, as inexact. -/
/-- Combine a register with `src`. -/
/-- Combine the top two registers and pop. -/
/-- Combine the top two registers. A `neutral` second operand leaves a number as it is. -/
/-- For `x` infinite or at most -1. A zero or infinite factor only changes its sign. -/
/-- One step toward the remainder of numbers whose exponents are `gap` apart. It leaves the low
/-- The bound on the error, in twentieths of a unit in the last place: 1 unit, or 1.35, and a half
/-- The domain ends at `1 - √2 / 2`. -/
/-- The processor picks the error, given the registers at `inputs`. The top bit of its answer
@[expose] public section
def adjustTop (neutral : X87Value → Bool) (op : FloatValue → FloatValue → Sem ExactResult) :
def approximated (f : ChipResult) (inputs : List StackPos)
def approximatedOne (f : ChipResult) (op : FloatValue → ExactResult) (x : X87Value) :
def approximatedTwo (f : ChipResult) (op : FloatValue → FloatValue → ExactResult) : Sem Unit := do
def atMostOne (f : ChipResult) (op : FloatValue → ExactResult) (x : X87Value) : Sem (Bits 80) := do
def changeSign (f : Bool → Bool) : Sem Unit := do
def ChipResult.bound (f : ChipResult) (mode : RoundMode) (factor : FloatValue) : Sem Nat := do
def ChipResult.isScaled (factor : FloatValue) : ChipResult → Bool
def ChipResult.slack : ChipResult → Nat
def CompareKind.order (kind : CompareKind) : X87Value → X87Value → Sem FloatOrder
def CompareKind.rejects (kind : CompareKind) : X87Value → Bool
def compareTop (kind : CompareKind) (src : Sem X87Value) (pops : Sem Unit)
def computeInto (dst : StackPos) (c : X87Control) (op : FloatValue → FloatValue → Sem ExactResult)
def execF2xm1 : Sem Unit := do
def execFxam : Sem Unit := do
def execFyl2xp1 : Sem Unit := do
def exponentialBeyond : FloatValue → Sem ExactResult
def FpremOp.mode : FpremOp → RoundMode
def FpremOp.remainder (op : FpremOp) : FloatValue → FloatValue → Sem ExactResult
def logarithmBeyond : (y x : FloatValue) → Sem ExactResult
def oneIfFinite : FloatValue → ExactResult
def outOfDomain (possible : List FloatException) : Sem (Bits 80) := do
def partialRemainder (u v gap : Nat) : Sem Nat := do
def roundToWhole (v : FloatValue) : Sem ExactResult := do
def setCodes (c3 c2 c0 : Bool) : Sem Unit :=
def setQuotientBits (q : Bits 3) : Sem Unit :=
def Trigonometric.apply (x : X87Value) : Trigonometric → Sem Unit
def Trigonometric.operand : Trigonometric → Sem X87Value
def Trigonometric.run (op : Trigonometric) : Sem Unit := do
def unusable (v : FloatValue) : Sem ExactResult := do
def X87Op.exact (mode : RoundMode) (a b : FloatValue) : X87Op → ExactResult
def X87Op.run (op : X87Op) (dst : StackPos) (src : X87Value) : Sem Unit := do
def X87Value.classCode : X87Value → Bits 3
end Insn
end Insn
end X86
module
more unless rounding is to nearest. SDM 1 8.3.10, APM 1 6.4.5.1. -/
namespace Insn
namespace Insn
namespace X86
open Extended (one indefinite)
open Insn Sem
public import X86.Arith.Series
public import X86.Insn.X87.Stack
says whether the approximation needed rounding; if not, C1 stays clear. -/
three bits of the quotient for the last step. SDM 3B 25.18.7.4. -/
