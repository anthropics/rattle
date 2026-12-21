



















      (own.contains .denormal || !needsDenormal)
      commitProgress
      raise (if r.cr4.osxmmexcpt then .simdError else .invalidOpcode)
    (f : (left right : Bits v.shape.bits) → Sem (Bits v.shape.bits)) : Sem Unit := do
    (f : LaneFn p) : Sem Unit := do
    (f : Mxcsr → Nat → FloatResult w) : Sem (Bits n) :=
    (read : VecSource → Sem (Bits k)) (src : VecSource) (f : Bits k → Mxcsr → Nat → FloatResult w) :
    (readScalar v.shape) v.right fun y c _ => f (p.control c) old x (Bits.zext w y))
    (readSource v.shape v.shape.bits) v.right
    (x : Bits n) (f : Mxcsr → Nat → FloatResult w) : Sem (Bits n) := do
    computeLanes rounding lanes x fun c i => (f second c i).after (f first c i)
    fun y c i => f i (p.control c) (old.lane w i) (x.lane w i) (y.lane w i))
    let early := raised.filter (·.isEarly)
    let flag := mayFlag (FloatException.all.filter raised.contains) rounding
    let masked := (← regs).mxcsr.allMasked
    let outOfRange := own.any [FloatException.overflow, .underflow].contains
    let own := (f c i).raised
    let r ← regs
    let raised := lanes.flatMap fun i => (f first masked i).raised
    let recorded := if early.all r.mxcsr.masked.get then raised else early
    let second ← beforeFault (read src) flag
    let usual := (← quirk .halfUnderflowAsMasked) && !own.contains .overflow &&
    modifyRegs fun s => { s with mxcsr := s.mxcsr.flagging recorded }
    pure (if ← usuallyIf .halfFaultFlagsFree usual outOfRange then [i] else [])
    Sem (Bits n) := do
    Sem Unit := do
    Sem Unit := do
    Sem.forM (fun e => maybe (persist fun r => { r with mxcsr := r.mxcsr.flagging [e] })) raised
    when (!recorded.all r.mxcsr.masked.get) do
    when (first != second) flag
    when (v.shape.encoding == .legacy) (flagAsMasked result)
    writeOrRestart v.shape.encoding (raise e)
  (v.operands FloatScalar.source p.lane).runLowest v.rounding (·.left) p f
  (v.operands FloatSource.source p.lane).runLanes (v.rounding FloatSource.rounding) p f
  (v.operands FloatSource.source p.lane).runLanes v.rounding p f
  computeLanesOn false rounding lanes x f
  else computeLanes rounding lanes x (f first)
  if ← src.mayReload then do
  let asMasked := fun (i : Nat) => do
  let c := rounding.apply (← regs).mxcsr
  let doubtful := if w == 16 && !raised.contains .inexact then lanes else []
  let f := if ← follows r then printed else usual
  let first ← read src
  let lanes ← activeAmong [0] v.shape.masking
  let masked := (← regs).mxcsr.masked
  let more := (← Sem.mapM asMasked doubtful).flatten.map (f c.allMasked)
  let old ← readVec v.shape.bits v.dst
  let old ← readVec w v.dst
  let raised := results.flatMap (·.raised)
  let result := f (← readVec v.shape.bits v.left) right
  let results := lanes.map (f c)
  let right ← readSource v.shape v.shape.bits v.right
  let w := p.format.width
  let w := p.format.width
  let x ← readVec v.shape.bits v.left
  let x ← readVec w v.left
  modifyRegs fun r => { r with mxcsr := r.mxcsr.allMasked }
  modifyRegs fun r => { r with mxcsr.masked := masked }
  onFault (do writeOrRestart v.shape.encoding (writeLanes v.shape v.dst (← result))) fun e => do
  pure (setLanes x (lanes.zip (results.map (·.value))))
  raiseSimdExceptions (raised ++ more.flatMap (·.raised)) rounding
  v.runEachLane .sae .bfloat16 fun _ => f
  void m
  writeLanes v.shape v.dst (← computeFrom (p.rounding encoded) (← activeLanes v.shape) x
  writeScalar v.shape v.dst (← computeFrom (p.rounding encoded) lanes (← readVec 128 (upper v))
  | .bfloat16, f => v.runBfloat16 .bf16FlushesEarly f (flushedEarly f)
  | .masked => modifyRegs fun s => { s with mxcsr := s.mxcsr.flagging raised }
  | .mem _ | .broadcast _ => shows .floatOperandReloaded
  | .mxcsr => do
  | .mxcsr | .masked =>
  | .reg _ => pure false
  | .sae | .static _ => pure ()
  | .sae | .static _ => pure ()
  | p, f => v.runEachLane encoded p fun _ => f
-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-! How vector floating-point instructions use MXCSR. -/
/-- Compute the lanes into `x` and report their exceptions together. A 16-bit overflow or underflow
/-- Each flag may be set for good, without a fault. -/
/-- Flag the exceptions that `m` raises when all are masked. -/
/-- Lane `i` is computed by `f i`. -/
/-- Read `src`, perhaps twice, and compute. The first value decides the operand exceptions, and
/-- Read both sources and write the vector that `f` computes. A legacy form that faults may first
/-- Record exceptions in MXCSR, and fault if one is unmasked. An unmasked operand exception
/-- The lanes are computed by `printed` if the processor follows `r`. -/
/-- The other lanes of the result come from `upper`. -/
/-- Whether the processor does what the manual prints, as bit 0 of its result for `u` records. -/
@[expose] public section
`halfFaultFlagsFree`, with `needsDenormal` only for a denormal operand. SDM 2 VCVTPS2PH and
def computeFrom {n w k : Nat} (rounding : Rounding) (lanes : List Nat) (x : Bits n)
def computeLanes {n w : Nat} (rounding : Rounding) (lanes : List Nat) (x : Bits n)
def computeLanesOn {n w : Nat} (needsDenormal : Bool) (rounding : Rounding) (lanes : List Nat)
def flagAsMasked {n : Nat} (m : Sem (Bits n)) : Sem Unit := do
def follows (u : ChipResult) : Sem Bool := do return ((← cpu).result u 1 []).bit 0
def mayFlag (raised : List FloatException) : Rounding → Sem Unit
def Operands.runBfloat16 (v : Operands) (r : ChipResult) (usual printed : LaneFn .bfloat16) :
def Operands.runEachLane (v : Operands) (encoded : Rounding) (p : Precision) (f : Nat → LaneFn p) :
def Operands.runLanes (v : Operands) (encoded : Rounding) : (p : Precision) → LaneFn p → Sem Unit
def Operands.runLowest (v : Operands) (encoded : Rounding) (upper : Operands → VReg) (p : Precision)
def Operands.runWhole (v : Operands)
def Packed.run (v : Packed FloatSource) (p : Precision) (f : LaneFn p) : Sem Unit :=
def raiseSimdExceptions (raised : List FloatException) : Rounding → Sem Unit
def Scalar.run (v : Scalar FloatScalar) (p : Precision) (f : LaneFn p) : Sem Unit :=
def Unary.run (v : Unary FloatSource) (p : Precision) (f : LaneFn p) : Sem Unit :=
def VecSource.mayReload : VecSource → Sem Bool
end X86.Insn
flag what it would raise if all were masked, and start again. -/
hides the exceptions of rounding. SDM 1 11.5. -/
may leave its flags if the second differs or faults. -/
module
namespace X86.Insn
open Sem
public import X86.Arith.FloatArith
public import X86.Insn.Simd.MmxOperand
public import X86.Syntax.LaneSize
that faults may also raise what it would if masked. On Intel an underflow does unless
VCVTSI2SH. -/
