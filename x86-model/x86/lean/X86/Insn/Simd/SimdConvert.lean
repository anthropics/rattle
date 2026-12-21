-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
module

public import X86.Arith.Convert
public import X86.Arith.Fp8
public import X86.Insn.Simd.FloatEnv

/-! Conversion between number formats. -/

@[expose] public section
namespace X86.Insn
open Sem

variable {n : Nat}

/-- Convert the given lanes of `x` and put the results into `rest`. -/
def Conversion.lanes {m : Nat} (k : Conversion) (rounding : Rounding) (lanes : List Nat)
    (x : Bits n) (rest : Bits m) : Sem (Bits m) :=
  computeLanes (k.reporting rounding) lanes rest fun c i =>
    k.apply c k.target.bits (x.lane k.source.bits i)

/-- The same for a source that may be read twice. -/
def Conversion.lanesFrom {m : Nat} (k : Conversion) (rounding : Rounding) (lanes : List Nat)
    (read : VecSource → Sem (Bits n)) (src : VecSource) (rest : Bits m) : Sem (Bits m) :=
  computeFrom (k.reporting rounding) lanes rest read src fun x c i =>
    k.apply c k.target.bits (x.lane k.source.bits i)

def Unary.convert (operands : Unary FloatSource) (k : Conversion) : Sem Unit := do
  let v := operands.operands FloatSource.source k.target
  let count := k.count v.shape.bits
  let read := readSource { v.shape with lane := k.source } (count * k.source.bits)
  let lanes ← activeAmong (List.range count) v.shape.masking
  let rounding := operands.rounding FloatSource.rounding
  writeLanes v.shape v.dst
    (← k.lanesFrom rounding lanes read v.right 0#(count * k.target.bits))

def convertInteger (sz : Size) (k : Conversion) (encoding : Encoding) (rounding : Rounding)
    (dst left : VReg) (src : GprMem) : Sem Unit := do
  writeVec encoding dst (← k.lanes rounding [0] (← src.read sz) (← readVec 128 left))

def Merged.convert (sz : Size) (k : Conversion) (v : Merged Unit GprMem) : Sem Unit :=
  convertInteger sz k v.encoding .mxcsr v.dst v.left v.src

def convertToGpr (k : Conversion) (dst : Gpr) (src : ScalarSource) : Sem Unit := do
  let s := src.shape k.source
  setGpr dst (← k.lanes src.rounding [0] (← readScalar s src.source) 0#64)

/-- A memory access, which Intel exempts from alignment checking. -/
def halfAccess {α : Type} (m : Sem α) : Sem α := do
  if ← quirk .halfConversionUnchecked then withoutAlignmentCheck m else m

/-- Denormal sources are not reported. -/
def execVcvtph2ps (v : Operands) (rounding : Rounding) : Sem Unit := do
  let s := v.shape
  let x ← halfAccess (readSource { s with lane := .b16 } (s.bits / 2) v.right)
  writeLanes s v.dst (← computeLanes rounding (← activeLanes s) 0#s.bits
    fun c i => (convertFloat .half .single c (x.lane 16 i)).without [.denormal])

/-- Fault if writing `n` bits would. -/
def VecDest.probe (s : Shape) (n : Nat) : VecDest → Sem Unit
  | .reg _ _ _ => pure ()
  | .mem (.evex _ (some _)) dst _ => do
    touchMasked n dst .write
    let dst ← opmaskBase dst
    let lanes ← maskedAccess s n dst .write
    probeEnds s.lane dst lanes
    void (lanePieces s.lane dst .write lanes)
  | .mem _ dst _ => void (locateMem dst (n / 8) .write)

/-- The store may fault before or after exceptions are recorded. SDM 3A 7.9. -/
def execVcvtps2ph (v : VecDest) (rounding : Rounding) (mode : Option RoundMode) : Sem Unit := do
  let s := v.shape .b16
  let probes ← shows .halfStoreFaultsFirst
  when probes (halfAccess (v.probe s (s.bits / 2)))
  let x ← readVec s.bits v.src
  let y ← computeLanesOn true rounding (← activeLanes (v.shape .b32)) 0#(s.bits / 2)
    fun c i => convertFloat .single .half { c with mode := mode.getD c.mode } (x.lane 32 i)
  when (!probes || (← anyBool)) commitProgress
  match v with
  | .reg _ dst _ => writeLanes s dst y
  | .mem _ dst _ => halfAccess (storeVec s .ordinary dst y)

def execVcvt2ps2phx (v : Operands) (rounding : Rounding) : Sem Unit := do
  let source := if ← shows .vcvt2ps2phxReadsAll then v.shape.noFaultSuppression else v.shape
  let low ← readSource { source with lane := .b32 } v.shape.bits v.right
  let high ← readVec v.shape.bits v.left
  let quiet ← shows .vcvt2ps2phxNeverFaults
  let reporting := if quiet then rounding.neverFaulting else rounding
  writeLanes v.shape v.dst (← Conversion.lanes (.float .single .half) reporting
