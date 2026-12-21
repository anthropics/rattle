-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
module

public import X86.Arith.Convert
public import X86.Arith.Shuffle
public import X86.Insn.Simd.FloatEnv
public import X86.Insn.Simd.SimdInt

/-! Floating-point arithmetic and comparison on vector registers. -/

@[expose] public section
namespace X86.Insn
open Sem

variable {n : Nat}

/-- One lanewise operation that reports its own exceptions. -/
def reportStage (t : FloatFormat) (f : Mxcsr → Bits t.width → Bits t.width → FloatResult t.width)
    (x y : Bits n) : Sem (Bits n) :=
  computeLanes .mxcsr (List.range (n / t.width)) x fun c i =>
    f c (x.lane t.width i) (y.lane t.width i)

/-- Each lane becomes the sum of itself and the lane at distance `d`, the lower one first. -/
def addPartners (t : FloatFormat) (d : Nat) (x : Bits n) : Sem (Bits n) :=
  reportStage t (fun c => Ieee.binary t c (Ieee.add c.mode))
    (Bits.ofLanes n t.width fun i => x.lane t.width (min i (i ^^^ d)))
    (Bits.ofLanes n t.width fun i => x.lane t.width (max i (i ^^^ d)))

/-- A NaN in lane `i` of `sums` may be any NaN of the same 128 bits of `terms`. -/
def anyNan (t : FloatFormat) (terms : List (Bits n)) (sums : Bits n) (i : Nat) :
    Sem (Bits t.width) :=
  let isNan := fun x => Ieee.isNan (Ieee.unpack t Mxcsr.initial x)
  let count := 128 / t.width
  let block := terms.flatMap fun x => (List.range' (i / count * count) count).map (x.lane t.width)
  let sum := sums.lane t.width i
  if !isNan sum then pure sum else do
    let x := (← undefinedResult .dotNan t.width) (i % count :: block.map Bits.toNat)
    pure (if isNan x && block.contains x then x else sum)

/-- Every product and sum is rounded, and each stage can fault. SDM 1 12.8.4. -/
def innerProduct (t : FloatFormat) (x y : Bits n) : Sem (Bits n) := do
  let products ← reportStage t (fun c => Ieee.binary t c (Ieee.mul t)) x y
  whenShownIf .vdppsHalvesApart (n == 256) do
    void (addPartners t 2 (← addPartners t 1 (products.lane 128 (← anyOf 0 [1]))))
  let pairs ← addPartners t 1 products
  let sums ← if t.width == 64 then pure pairs else addPartners t 2 pairs
  if ← quirk .dotProductLowestNan then pure sums
  else do
    let lanes ← Sem.mapM (anyNan t [products, pairs] sums) (List.range (n / t.width))
    pure (Bits.ofList n lanes)

/-- Add the product of element `i` of two pairs. -/
def addProduct (format : Format16) (a b : Bits 32) (i : Nat) (sum : Bits 32) : Bits 32 :=
  let element := fun (pair : Bits 32) => format.toSingle (pair.lane 16 i)
  Ieee.flushedMulAdd (element a) (element b) sum

/-- Compare the lanes of the low `n` bits. -/
def compareToMask (q : FloatPredicate) (p : Precision) (encoded : Rounding)
    (mask : Option Writemask) (dst : KReg) (left : VReg) (right : Sem (Bits n)) : Sem Unit := do
  let w := p.format.width
  let x ← readVec n left
  let y ← right
