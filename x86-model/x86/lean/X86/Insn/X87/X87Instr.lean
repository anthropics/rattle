-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
module

public import X86.Insn.X87.Arithmetic
public import X86.Insn.X87.Environment
public import X86.Insn.X87.LoadStore
public import X86.Insn.X87.Wait
public import X86.Arith.Scalar

/-! x87 instructions: what each does, then the bookkeeping they share. -/

@[expose] public section
namespace X86.Insn
open Sem
open Extended (indefinite)

/-- FCOMI clears OF, SF and AF, except under `fcomiKeepsFlags`. -/
def clearOtherFlags : Sem Unit := do
  let old := (← regs).flags
  unlessShownIf .fcomiKeepsFlags (old.of || old.sf || old.af)
    (setFlags fun f => { f with of := false, sf := false, af := false })

/-- A denormal is pushed even if its exception is unmasked, except under `denormalLoadStops`. SDM
2 FLD. -/
def pushLoaded (x : Bits 80) : Sem Unit := do
  unlessShownIf .denormalLoadStops ((← x87).stopped [.denormal]) (pushSt x)

def popTwice : Sem Unit := do
  popSt
  popSt

def X87Cond.toCond : X87Cond → Cond
  | .below => .below
  | .equal => .equal
  | .belowOrEqual => .belowOrEqual
  | .unordered => .parityEven
  | .notBelow => .aboveOrEqual
  | .notEqual => .notEqual
  | .notBelowOrEqual => .above
  | .notUnordered => .parityOdd

def X87Numeric.exec : X87Numeric → Sem Unit
  | .fld src => do pushLoaded (← src.loaded)  -- FLD FILD FBLD
  | .fldConst c => do pushSt (← beforePush indefinite c.value)
  | .fst dst => dst.writeTop .short  -- FST FIST
  | .fstp dst => do  -- FSTP FISTP FBSTP
    dst.writeTop id
    popSt
  | .fstpnce i => do
    let f ← x87
    when (f.holds st0) (writeSt i (f.st st0))
    popSt
  | .fisttp size a => do
    writeConverted a fun _ => Extended.toSigned size.bits .towardZero
    popSt
  | .fxch i => do
    let x ← copySt st0
    writeSt st0 (← copySt i)
    writeSt i x
  | .fcmov cond i => do
    match ← readSt st0, ← readSt i with
    | some x, some y => writeSt st0 (if cond.toCond.holds (← regs).flags then y else x)
    | _, _ => writeSt st0 indefinite
  | .arithSt0 op src => do op.run st0 (← src.value)  -- FADD FSUBR FIADD FIDIVR and so on
  | .arithSti op dst after => do  -- FADD FMUL FSUB FSUBR FDIV FDIVR, and FADDP and so on
    op.run dst (← valueSt st0)
    after.run
  | .fcom src after => compareTop .signaling src.value after.run setCodes  -- FCOM FICOM
  | .fucom src after => compareTop .quiet (valueSt src) after.run setCodes
  | .fcompp kind => compareTop kind (valueSt st1) popTwice setCodes  -- FCOMPP FUCOMPP
  | .fcomi kind src after => do  -- FCOMI FUCOMI
    clearOtherFlags
    compareTop kind (valueSt src) after.run fun zf pf cf =>
      setFlags fun f => { f with zf := zf, pf := pf, cf := cf }
  | .ftst => compareTop .signaling (pure (.number (.finite false 0) false)) (pure ()) setCodes
  | .fxam => execFxam
  | .fprem op => adjustTop X87Value.isInfinite op.remainder
  | .fscale => adjustTop X87Value.isZero fun x y => pure (Extended.scale x y)
  | .fabs => changeSign fun _ => false
  | .fchs => changeSign fun s => !s
  | .fsqrt => do
    let root := fun x _ => pure (Ieee.sqrt Extended.format x)
    computeInto st0 (← chosenPrecision) root (← valueSt st0)
  | .frndint => do computeInto st0 (← fullPrecision) (fun x _ => roundToWhole x) (← valueSt st0)
  | .fxtract => do
    let x ← beforePush .unsupported (valueSt st0)
    writeSt st0 (← computeOne Extended.exponent x)
    pushSt (← computeOne Extended.significand x)
  | .trigonometric op => op.run
  | .fpatan => approximatedTwo .atan Series.fpatan
  | .f2xm1 => execF2xm1
  | .fyl2x => approximatedTwo .log2 Series.fyl2x
  | .fyl2xp1 => execFyl2xp1
  | .ffree i after => do
    freeSt i
    after.run
  | .fincstp => moveTop 1#3
  | .fdecstp => moveTop (-1#3)
  | .fnop => pure ()

