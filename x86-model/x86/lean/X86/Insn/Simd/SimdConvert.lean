






















        format.nearest (rule x) x
        let x := Bits.lane (high ++ low) 16 i
      (← Conversion.lanes (.fromInt .signed .b32 p.ieee) .mxcsr [0, 1] x (← readVec 128 dst))
      fun _ _ _ x => mapLanes 32 (fun pair => format.toSingle (elements.pick pair)) x
      fun n _ high low => Bits.ofLanes n 8 fun i =>
      fun n _ high low => toBfloat16Lanes n (high ++ low)
      read v.right (← readVec 128 v.left))
      ⟨.whole .vex length.length .b16, dst, dst, elements.source src⟩ Shape.faultSuppression
    (dst left : VReg) (src : GprMem) : Sem Unit := do
    (read : VecSource → Sem (Bits n)) (src : VecSource) (rest : Bits m) : Sem (Bits m) :=
    (v.operands id .b16).narrowToBytes fun _ x => format.nearest (rule x) x
    (v.operands id .b16).run (Shape.allLanesOf .b32)
    (v.operands id .b8).run (Shape.allLanesOf .b16)
    (x : Bits n) (rest : Bits m) : Sem (Bits m) :=
    (← activeLanes v.shape) (high ++ low) high)
    (← k.lanesFrom rounding lanes read v.right 0#(count * k.target.bits))
    convertBiased format (← tooLarge.forInput format) (v.operands id .b16)
    convertInteger size.size (.fromInt sign size.embed p) .evex (.static mode) dst left src
    execVcvtph2ps (v.operands FloatScalar.source .b32) (v.rounding FloatScalar.rounding)
    execVcvtps2ph (.reg (.evex .v512 masking) dst src) .sae mode
    fun c i => (convertFloat .half .single c (x.lane 16 i)).without [.denormal])
    fun c i => convertFloat .single .half { c with mode := mode.getD c.mode } (x.lane 32 i)
    if skips && denormal then format.nearest (rule x) x else biased
    k.apply c k.target.bits (x.lane k.source.bits i)
    k.apply c k.target.bits (x.lane k.source.bits i)
    let biased := format.biased (rule x) (biases.lane 8 (stride * i)) x
    let denormal := Ieee.subnormal Ieee.half (Ieee.unpack Ieee.half Mxcsr.initial x)
    let dst ← opmaskBase dst
    let lane := p.precision.lane
    let lanes ← activeAmong [0] v.shape.masking
    let lanes ← maskedAccess s n dst .write
    let read := readScalar { v.shape with lane := src.precision.lane }
    let rule ← tooLarge.forInput format
    let rule ← tooLarge.forInput format
    let v := operands.operands FloatScalar.source dst.precision.lane
    let v := operands.operands id .b32
    let v := operands.operands VecMem.source .b16
    let x ← loadForMmx (readSource (.whole .legacy .v128 lane) (2 * lane.bits) src.source)
    let x ← readSource v.shape v.shape.bits v.right
    let x ← readSource { v.shape with lane := .b8 } (v.shape.bits / 2) v.right
    let x ← src.read
    Operands.run
    probeEnds s.lane dst lanes
    touchMasked n dst .write
    void (lanePieces s.lane dst .write lanes)
    writeLanes v.shape v.dst (Bits.ofLanes v.shape.bits 16 fun i => Format8.hf8.toHalf (x.lane 8 i))
    writeLanes { v.shape with lane := .b16 } v.dst (toBfloat16Lanes (v.shape.bits / 2) x)
    writeMmx dst (← Conversion.lanes (.toInt fraction p.ieee .signed .b32) .mxcsr [0, 1] x 0#64)
    writeScalar v.shape v.dst (← Conversion.lanesFrom (.float src dst) operands.rounding lanes
    writeVec .legacy dst
  computeFrom (k.reporting rounding) lanes rest read src fun x c i =>
  computeLanes (k.reporting rounding) lanes rest fun c i =>
  convertInteger sz k v.encoding .mxcsr v.dst v.left v.src
  if ← quirk .halfConversionUnchecked then withoutAlignmentCheck m else m
  let biases ← readVec v.shape.bits v.left
  let bytes := v.shape.lanes.map fun i => f i (x.lane 16 i)
  let count := k.count v.shape.bits
  let high ← readVec v.shape.bits v.left
  let infinite := if ← follows format.sparesInfinity then .notFinite else tooLarge
  let lanes ← activeAmong (List.range count) v.shape.masking
  let low ← readSource { source with lane := .b32 } v.shape.bits v.right
  let probes ← shows .halfStoreFaultsFirst
  let quiet ← shows .vcvt2ps2phxNeverFaults
  let read := readSource { v.shape with lane := k.source } (count * k.source.bits)
  let reporting := if quiet then rounding.neverFaulting else rounding
  let rounding := operands.rounding FloatSource.rounding
  let s := src.shape k.source
  let s := v.shape
  let s := v.shape .b16
  let skips ← follows .biasSkipsDenormal
  let source := if ← shows .vcvt2ps2phxReadsAll then v.shape.noFaultSuppression else v.shape
  let stride := if ← follows .biasesAdjacent then 1 else 2
  let v := operands.operands FloatSource.source k.target
  let x ← halfAccess (readSource { s with lane := .b16 } (s.bits / 2) v.right)
  let x ← readSource v.shape.noFaultSuppression v.shape.bits v.right
  let x ← readVec s.bits v.src
  let y ← computeLanesOn true rounding (← activeLanes (v.shape .b32)) 0#(s.bits / 2)
  match v with
  pure fun x => if Ieee.isInfinity Ieee.half x then infinite else tooLarge
  setGpr dst (← k.lanes src.rounding [0] (← readScalar s src.source) 0#64)
  v.narrowToBytes fun i x =>
  when (!probes || (← anyBool)) commitProgress
  when probes (halfAccess (v.probe s (s.bits / 2)))
  writeLanes s v.dst (← computeLanes rounding (← activeLanes s) 0#s.bits
  writeLanes v.shape v.dst
  writeLanes v.shape v.dst (← Conversion.lanes (.float .single .half) reporting
  writeLanes { v.shape with lane := .b8 } v.dst (Bits.ofList (v.shape.bits / 2) bytes)
  writeVec encoding dst (← k.lanes rounding [0] (← src.read sz) (← readVec 128 left))
  | .bf8 => .bf8SparesInfinity
  | .biasedToFp8 format tooLarge v => do
  | .broadcast => .broadcast a
  | .fromGpr sign size p v => v.convert size.size (.fromInt sign size.embed p)
  | .fromGprStatic sign size p mode dst left src =>
  | .fromMmx p dst src => do
  | .halfPairToFp8 format tooLarge v => do
  | .halfToFp8 format tooLarge v => do
  | .hf8 => .hf8SparesInfinity
  | .loadSingles format elements length dst src =>  -- VCVTNEE VCVTNEO VBCSTNE
  | .mem (.evex _ (some _)) dst _ => do
  | .mem _ dst _ => halfAccess (storeVec s .ordinary dst y)
  | .mem _ dst _ => void (locateMem dst (n / 8) .write)
  | .odd => x.lane 16 1
  | .packed k v => v.convert k
  | .reg _ _ _ => pure ()
  | .reg _ dst _ => writeLanes s dst y
  | .scalar src dst operands => do
  | .toGpr fraction p sign size dst src => convertToGpr (.toInt fraction p sign size.embed) dst src
  | .toGprSaturated p sign size dst src => convertToGpr (.toSaturated p sign size) dst (.evex src)
  | .toMmx fraction p dst src => do
  | .vcvt2ps2phx v => execVcvt2ps2phx (v.operands FloatSource.source .b16) v.rounding
  | .vcvthf82ph operands => do
  | .vcvtne2ps2bf16 v =>
  | .vcvtneps2bf16 operands => do
  | .vcvtph2ps v =>
  | .vcvtps2ph v mode => execVcvtps2ph v .mxcsr mode
  | .vcvtps2phSae masking dst src mode =>
  | _ => .mem a
  | _ => x.lane 16 0
-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-! Conversion between number formats. -/
/-- A memory access, which Intel exempts from alignment checking. -/
/-- Convert the given lanes of `x` and put the results into `rest`. -/
/-- Denormal sources are not reported. -/
/-- Fault if writing `n` bits would. -/
/-- Lane `i` of the right source gives byte `i` of a result half as long. -/
/-- The biases are bytes of `left`. -/
/-- The same for a source that may be read twice. -/
/-- The store may fault before or after exceptions are recorded. SDM 3A 7.9. -/
@[expose] public section
def Conversion.lanes {m : Nat} (k : Conversion) (rounding : Rounding) (lanes : List Nat)
def Conversion.lanesFrom {m : Nat} (k : Conversion) (rounding : Rounding) (lanes : List Nat)
def convertBiased (format : Format8) (rule : Bits 16 → TooLarge) (v : Operands) : Sem Unit := do
def convertInteger (sz : Size) (k : Conversion) (encoding : Encoding) (rounding : Rounding)
def convertToGpr (k : Conversion) (dst : Gpr) (src : ScalarSource) : Sem Unit := do
def Elements.pick (x : Bits 32) : Elements → Bits 16
def Elements.source (a : Address) : Elements → VecSource
def execVcvt2ps2phx (v : Operands) (rounding : Rounding) : Sem Unit := do
def execVcvtph2ps (v : Operands) (rounding : Rounding) : Sem Unit := do
def execVcvtps2ph (v : VecDest) (rounding : Rounding) (mode : Option RoundMode) : Sem Unit := do
def Format8.sparesInfinity : Format8 → ChipResult
def halfAccess {α : Type} (m : Sem α) : Sem α := do
def Merged.convert (sz : Size) (k : Conversion) (v : Merged Unit GprMem) : Sem Unit :=
def Operands.narrowToBytes (v : Operands) (f : Nat → Bits 16 → Bits 8) : Sem Unit := do
def SimdConvert.run : SimdConvert → Sem Unit
def TooLarge.forInput (tooLarge : TooLarge) (format : Format8) : Sem (Bits 16 → TooLarge) := do
def Unary.convert (operands : Unary FloatSource) (k : Conversion) : Sem Unit := do
def VecDest.probe (s : Shape) (n : Nat) : VecDest → Sem Unit
end X86.Insn
module
namespace X86.Insn
open Sem
public import X86.Arith.Convert
public import X86.Arith.Fp8
public import X86.Insn.Simd.FloatEnv
variable {n : Nat}
