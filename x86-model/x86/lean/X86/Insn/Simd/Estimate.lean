-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
module

public import X86.Insn.Simd.FloatEnv

/-! Estimates of `1 / x` and `1 / √x`. The processor picks a number within the documented relative
error; no exception is raised. SDM 2B RCPPS, 2C VRCP14PD and VRCPPH; APM 4 the same;
AVX10.2 7.12 and 7.15. -/

@[expose] public section
namespace X86.Insn
open Sem Ieee

inductive Accuracy
  | coarse
  | fine (precision : Precision)

abbrev Accuracy.precision : Accuracy → Precision
  | .coarse => .single
  | .fine p => p

/-- The bound on the relative error, in multiples of `2 ^ -14`. -/
def Accuracy.error : Accuracy → Nat
  | .coarse => 6
  | .fine .half => 9
  | .fine .bfloat16 => 65
  | .fine _ => 1

/-- The order of the bound: the coarse and half-precision estimates may reach it. -/
def Accuracy.within (x y : Nat) : Accuracy → Bool
  | .coarse | .fine .half => x ≤ᵇ y
  | .fine _ => x <ᵇ y

/-- The result `y` solves `y ^ root * x = 1`. -/
def EstimateOp.root : EstimateOp → Nat
  | .rcp => 1
  | .rsqrt => 2

def EstimateOp.result : EstimateOp → Accuracy → ChipResult
  | .rcp, .coarse => .rcp
  | .rsqrt, .coarse => .rsqrt
  | .rcp, .fine .bfloat16 => .rcpBf16
  | .rsqrt, .fine .bfloat16 => .rsqrtBf16
  | .rcp, .fine _ => .rcp14
  | .rsqrt, .fine _ => .rsqrt14

/-- The true result; a root is rounded down to a whole unit. -/
def EstimateOp.exact (t : FloatFormat) : EstimateOp → FloatValue → ExactResult
  | .rsqrt, .finite false u =>
