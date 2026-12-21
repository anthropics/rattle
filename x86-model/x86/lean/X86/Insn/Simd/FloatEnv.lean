-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
module

public import X86.Insn.Simd.MmxOperand
public import X86.Arith.FloatArith
public import X86.Syntax.LaneSize

/-! How vector floating-point instructions use MXCSR. -/

@[expose] public section
namespace X86.Insn
open Sem

/-- Record exceptions in MXCSR, and fault if one is unmasked. An unmasked operand exception
hides the exceptions of rounding. SDM 1 11.5. -/
def raiseSimdExceptions (raised : List FloatException) : Rounding → Sem Unit
  | .sae | .static _ => pure ()
  | .masked => modifyRegs fun s => { s with mxcsr := s.mxcsr.flagging raised }
  | .mxcsr => do
    let r ← regs
    let early := raised.filter (·.isEarly)
    let recorded := if early.all r.mxcsr.masked.get then raised else early
    modifyRegs fun s => { s with mxcsr := s.mxcsr.flagging recorded }
    when (!recorded.all r.mxcsr.masked.get) do
      commitProgress
      raise (if r.cr4.osxmmexcpt then .simdError else .invalidOpcode)

/-- Compute the lanes into `x` and report their exceptions together. A 16-bit overflow or underflow
that faults may also raise what it would if masked. On Intel an underflow does unless
`halfFaultFlagsFree`, with `needsDenormal` only for a denormal operand. SDM 2 VCVTPS2PH and
VCVTSI2SH. -/
def computeLanesOn {n w : Nat} (needsDenormal : Bool) (rounding : Rounding) (lanes : List Nat)
    (x : Bits n) (f : Mxcsr → Nat → FloatResult w) : Sem (Bits n) := do
  let c := rounding.apply (← regs).mxcsr
  let results := lanes.map (f c)
  let raised := results.flatMap (·.raised)
  let asMasked := fun (i : Nat) => do
    let own := (f c i).raised
    let usual := (← quirk .halfUnderflowAsMasked) && !own.contains .overflow &&
      (own.contains .denormal || !needsDenormal)
    let outOfRange := own.any [FloatException.overflow, .underflow].contains
    pure (if ← usuallyIf .halfFaultFlagsFree usual outOfRange then [i] else [])
  let doubtful := if w == 16 && !raised.contains .inexact then lanes else []
  let more := (← Sem.mapM asMasked doubtful).flatten.map (f c.allMasked)
  raiseSimdExceptions (raised ++ more.flatMap (·.raised)) rounding
  pure (setLanes x (lanes.zip (results.map (·.value))))

def computeLanes {n w : Nat} (rounding : Rounding) (lanes : List Nat) (x : Bits n)
    (f : Mxcsr → Nat → FloatResult w) : Sem (Bits n) :=
  computeLanesOn false rounding lanes x f

def VecSource.mayReload : VecSource → Sem Bool
  | .reg _ => pure false
  | .mem _ | .broadcast _ => shows .floatOperandReloaded

/-- Each flag may be set for good, without a fault. -/
def mayFlag (raised : List FloatException) : Rounding → Sem Unit
  | .mxcsr | .masked =>
    Sem.forM (fun e => maybe (persist fun r => { r with mxcsr := r.mxcsr.flagging [e] })) raised
  | .sae | .static _ => pure ()

/-- Read `src`, perhaps twice, and compute. The first value decides the operand exceptions, and
may leave its flags if the second differs or faults. -/
def computeFrom {n w k : Nat} (rounding : Rounding) (lanes : List Nat) (x : Bits n)
    (read : VecSource → Sem (Bits k)) (src : VecSource) (f : Bits k → Mxcsr → Nat → FloatResult w) :
    Sem (Bits n) := do
  let first ← read src
  if ← src.mayReload then do
