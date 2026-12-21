















        (fun y => Bits.msb y == s && withinError t c a op.root u (unpack t Mxcsr.initial y)) best
      boundedResult (op.result a) [Bits.toNat x, if c.flushToZero then 1 else 0]
    Bool :=
    else
    else a.within low (product (v + 1)) && a.within (product (v - 1)) high
    else if c.flushToZero then v == 0 && low <ᵇ product (smallestNormal t)
    if smallestNormal t ≤ᵇ v then a.within low (product v) && a.within (product v) high
    if u == 0 then .infinite false else .ratio false (Nat.sqrt (one t ^ 3 / u)) 1
    if ← usuallyIf .estimateOnlyBounded true (a.exactOn op.root u) then pure best
    pure (if ← shows .halfEstimateFlushes then .flushing else .initial)
    Sem (Bits a.precision.format.width) :=
    Sem (Bits n) := do
  let best := (unary t c (op.exact t) x).value
  let c ← a.control
  let high := (2 ^ 14 + a.error) ^ root * one t ^ (root + 1)
  let low := (2 ^ 14 - a.error) ^ root * one t ^ (root + 1)
  let product := fun v => (2 ^ 14 * v) ^ root * u
  let results ← Sem.mapM (fun i => estimate op a c (x.lane a.precision.format.width i)) lanes
  let t := a.precision.format
  match result with
  match unpack t c x, unpack t c best with
  pure (setLanes x (lanes.zip results))
  | .coarse => .single
  | .coarse => 6
  | .coarse => false
  | .coarse | .fine .bfloat16 => pure Mxcsr.flushing
  | .coarse | .fine .half => x ≤ᵇ y
  | .fine .bfloat16 => 65
  | .fine .half => 9
  | .fine .half => do
  | .fine _ => 1
  | .fine _ => do return Rounding.apply (← regs).mxcsr (.static .nearest)
  | .fine _ => x <ᵇ y
  | .fine p => p
  | .fine p => u == 2 ^ Nat.log2 u && (Nat.log2 u + Nat.log2 (one p.format)) % root == 0
  | .finite _ v =>
  | .finite s u, .finite _ _ => do
  | .rcp => 1
  | .rcp, .coarse => .rcp
  | .rcp, .fine .bfloat16 => .rcpBf16
  | .rcp, .fine _ => .rcp14
  | .rsqrt => 2
  | .rsqrt, .coarse => .rsqrt
  | .rsqrt, .fine .bfloat16 => .rsqrtBf16
  | .rsqrt, .fine _ => .rsqrt14
  | .rsqrt, .finite false u =>
  | .rsqrt, .finite true u => if u == 0 then .infinite true else .invalid
  | .rsqrt, .infinity true => .invalid
  | _ => false
  | _, _ => pure best
  | _, v => div t (.finite false (one t)) v
  | coarse
  | fine (precision : Precision)
-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-! Estimates of `1 / x` and `1 / √x`. The processor picks a number within the documented relative
/-- A fine estimate is exact when the result is a power of two. SDM 2C VRCP14PD, VRSQRT14PD. -/
/-- Only the two denormal switches matter. -/
/-- The bound on the relative error, in multiples of `2 ^ -14`. -/
/-- The order of the bound: the coarse and half-precision estimates may reach it. -/
/-- The result `y` solves `y ^ root * x = 1`. -/
/-- The true result; a root is rounded down to a whole unit. -/
/-- Whether a magnitude is allowed for an operand of `u` units. An estimate below the normal range
@[expose] public section
abbrev Accuracy.precision : Accuracy → Precision
AVX10.2 7.12 and 7.15. -/
becomes zero, or a denormal that may be off by one more unit. -/
def Accuracy.control : Accuracy → Sem Mxcsr
def Accuracy.error : Accuracy → Nat
def Accuracy.exactOn (root u : Nat) : Accuracy → Bool
def Accuracy.within (x y : Nat) : Accuracy → Bool
def estimate (op : EstimateOp) (a : Accuracy) (c : Mxcsr) (x : Bits a.precision.format.width) :
def estimateLanes {n : Nat} (op : EstimateOp) (a : Accuracy) (lanes : List Nat) (x : Bits n) :
def EstimateOp.exact (t : FloatFormat) : EstimateOp → FloatValue → ExactResult
def EstimateOp.result : EstimateOp → Accuracy → ChipResult
def EstimateOp.root : EstimateOp → Nat
def withinError (t : FloatFormat) (c : Mxcsr) (a : Accuracy) (root u : Nat) (result : FloatValue) :
end X86.Insn
error; no exception is raised. SDM 2B RCPPS, 2C VRCP14PD and VRCPPH; APM 4 the same;
inductive Accuracy
module
namespace X86.Insn
open Sem Ieee
public import X86.Insn.Simd.FloatEnv
