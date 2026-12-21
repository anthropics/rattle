


















      let x ← anyBits 80
      setFlags fun f => { f with zf := zf, pf := pf, cf := cf }
      setX87 fun f => { f with lastData := x.zext 64, lastDs := x.slice 64 16 }
    (setFlags fun f => { f with of := false, sf := false, af := false })
    after.run
    after.run
    clearOtherFlags
    compareTop kind (valueSt src) after.run fun zf pf cf =>
    computeInto st0 (← chosenPrecision) root (← valueSt st0)
    dst.writeTop id
    execFninit
    freeSt i
    i.clearCodes
    i.undefineCodes
    let f ← x87
    let offset ← effectiveAddress a
    let r ← regs
    let root := fun x _ => pure (Ieee.sqrt Extended.format x)
    let selector := (r.segment a.seg).selector.toBits
    let tag ← if Segmentation.tagged r offset then anyBits 16 else pure (offset.slice 48 16)
    let x ← beforePush .unsupported (valueSt st0)
    let x ← copySt st0
    let x ← readMem .b16 src
    match ← readSt st0, ← readSt i with
    mayUndefine undefineAllCodes
    mayUndefine undefineAllCodes
    mayUndefine undefineAllCodes
    mayUndefine undefineAllCodes
    mayUndefine undefineAllCodes
    mayUndefine undefineAllCodes
    op.run dst (← valueSt st0)
    popSt
    popSt
    popSt
    pushSt (← computeOne Extended.significand x)
    recordInstruction opcode i.memory
    saveX87 layout 0 dst
    saveX87 layout 8 dst
    setX87 fun f => { f with control := X87Control.ofBits x }
    setX87 fun f => { f with control.masked := Table.const true }
    setX87 fun f => { f with lastData := offset.splice 48 tag, lastDs := selector }
    setX87Status fun s => { s with raised := Table.const false, stackFault := false }
    stoppable i.stops i.exec
    store (← locateMem dst 2 .write) (← x87).control.toBits
    store (← locateMem dst 2 .write) (← x87).statusWord
    when (f.holds st0) (writeSt i (f.st st0))
    whenShown .dataPointerLost do
    writeConverted a fun _ => Extended.toSigned size.bits .towardZero
    writeGpr .b16 .rax (← x87).statusWord
    writeSt i x
    writeSt st0 (← computeOne Extended.exponent x)
    writeSt st0 (← copySt i)
    | _, _ => writeSt st0 indefinite
    | some x, some y => writeSt st0 (if cond.toCond.holds (← regs).flags then y else x)
  i.exec
  let old := (← regs).flags
  let pending := (← x87).pending
  let start ← startRegs
  popSt
  popSt
  setX87 fun f => { f with lastIp := start.rip, lastCs := start.cs.selector.toBits }
  unlessShownIf .denormalLoadStops ((← x87).stopped [.denormal]) (pushSt x)
  unlessShownIf .fcomiKeepsFlags (old.of || old.sf || old.af)
  when (pending || !(← cpu).has Feature.x87DataOnException) (recordData data)
  when (pending || !(← quirk .opcodeOnException)) (setX87 fun f => { f with lastOpcode := opcode })
  when i.waits x87Wait
  | .arithSt0 op src => do op.run st0 (← src.value)  -- FADD FSUBR FIADD FIDIVR and so on
  | .arithSti op dst after => do  -- FADD FMUL FSUB FSUBR FDIV FDIVR, and FADDP and so on
  | .below => .below
  | .belowOrEqual => .belowOrEqual
  | .equal => .equal
  | .f2xm1 => execF2xm1
  | .fabs => changeSign fun _ => false
  | .fchs => changeSign fun s => !s
  | .fcmov _ _ | .fnop => pure ()
  | .fcmov cond i => do
  | .fcom _ _ | .fucom _ _ | .fcompp _ | .fcomi _ _ _ | .ftst => []
  | .fcom _ _ | .fucom _ _ | .fcompp _ | .fcomi _ _ _ | .ftst => pure ()
  | .fcom src after => compareTop .signaling src.value after.run setCodes  -- FCOM FICOM
  | .fcomi _ _ _ => do whenShownIf .fcomiClearsC1 (← x87).status.c1 (setC1 false)
  | .fcomi kind src after => do  -- FCOMI FUCOMI
  | .fcompp _ | .fcomi _ _ _ | .fprem _ | .trigonometric _ | .ffree _ _
  | .fcompp kind => compareTop kind (valueSt st1) popTwice setCodes  -- FCOMPP FUCOMPP
  | .fdecstp => moveTop (-1#3)
  | .ffree _ _ | .fnop => mayUndefine undefineAllCodes
  | .ffree i after => do
  | .fincstp => moveTop 1#3
  | .fisttp size a => do
  | .fld (.mem _ a) | .fstp (.mem _ a) | .fisttp _ a => some a
  | .fld (.reg _) | .fstp (.reg _) | .fst (.reg _) | .arithSt0 _ (.reg _) | .fcom (.reg _) _
  | .fld _ => [.invalid]
  | .fld src => do pushLoaded (← src.loaded)  -- FLD FILD FBLD
  | .fldConst _ | .fstpnce _ | .fxch _ | .fcmov _ _ | .arithSti _ _ _ | .fucom _ _
  | .fldConst c => do pushSt (← beforePush indefinite c.value)
  | .fldcw src => do
  | .fldenv layout src => restoreX87 layout 0 src
  | .fnclex => do
  | .fninit => execFninit
  | .fnop => pure ()
  | .fnsave layout dst => do
  | .fnstcw _ | .fnstsw _ | .fnstenv _ _ | .fnsave _ _ | .fninit | .fnclex | .feni | .fdisi
  | .fnstcw dst => do
  | .fnstenv layout dst => do
  | .fnstsw (some dst) => do
  | .fnstsw none => do
  | .fpatan => approximatedTwo .atan Series.fpatan
  | .fprem _ | .trigonometric _ => setX87Status fun s => { s with c1 := false, c2 := false }
  | .fprem op => adjustTop X87Value.isInfinite op.remainder
  | .frndint => do computeInto st0 (← fullPrecision) (fun x _ => roundToWhole x) (← valueSt st0)
  | .frstor layout src => restoreX87 layout 8 src
  | .fscale => adjustTop X87Value.isZero fun x y => pure (Extended.scale x y)
  | .fsetpm => false
  | .fsqrt => do
  | .fst (.mem _ a) | .arithSt0 _ (.mem _ a) | .fcom (.mem _ a) _ => some a
  | .fst _ | .fstp _ | .fisttp _ _ => storeStops
  | .fst dst => dst.writeTop .short  -- FST FIST
  | .fstp dst => do  -- FSTP FISTP FBSTP
  | .fstpnce i => do
  | .ftst => compareTop .signaling (pure (.number (.finite false 0) false)) (pure ()) setCodes
  | .ftst | .fxam | .fabs | .fchs | .fsqrt | .frndint | .fscale | .fxtract | .f2xm1 | .fyl2x
  | .fucom src after => compareTop .quiet (valueSt src) after.run setCodes
  | .fwait | .feni | .fdisi | .fsetpm => pure ()
  | .fxam => execFxam
  | .fxam | .fprem _ => pure ()
  | .fxch i => do
  | .fxtract => do
  | .fyl2x => approximatedTwo .log2 Series.fyl2x
  | .fyl2xp1 => execFyl2xp1
  | .fyl2xp1 | .fpatan | .fincstp | .fdecstp | .fnop => none
  | .notBelow => .aboveOrEqual
  | .notBelowOrEqual => .above
  | .notEqual => .notEqual
  | .notUnordered => .parityOdd
  | .numeric _ _ | .fldcw _ | .fldenv _ _ | .frstor _ _ | .fwait => true
  | .numeric opcode i => withOwnExceptions do
  | .trigonometric _ => mayUndefine undefineC3C0
  | .trigonometric op => op.run
  | .unordered => .parityEven
  | _ => mayUndefine undefineC3C2C0
  | _ => operandStops
  | _ => setC1 false
  | none => do
  | some a => do
-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-! x87 instructions: what each does, then the bookkeeping they share. -/
/-- A denormal is pushed even if its exception is unmasked, except under `denormalLoadStops`. SDM
/-- Chips keep the codes that SDM 1 8.1.3.2 leaves undefined. -/
/-- FCOMI clears OF, SF and AF, except under `fcomiKeepsFlags`. -/
/-- FWAIT keeps the condition codes: FSTSW is FWAIT then FNSTSW, and must see them.
/-- Neither manual promises that an address tag is recorded. APM 2 5.10.3. -/
/-- Note the instruction for exception handlers. SDM 1 8.1.8 and 8.1.9, APM 1 6.2.5. -/
/-- The condition codes that are zero unless the instruction sets them. -/
/-- The exceptions that stop the instruction if unmasked. Comparisons stop themselves. -/
2 FLD. -/
@[expose] public section
def clearOtherFlags : Sem Unit := do
def mayUndefine (codes : Sem Unit) : Sem Unit := whenShown .unsetCodesFree codes
def popTwice : Sem Unit := do
def pushLoaded (x : Bits 80) : Sem Unit := do
def recordData : Option Address → Sem Unit
def recordInstruction (opcode : Bits 11) (data : Option Address) : Sem Unit := do
def X87Cond.toCond : X87Cond → Cond
def X87Instr.exec : X87Instr → Sem Unit
def X87Instr.run (i : X87Instr) : Sem Unit := do
def X87Instr.waits : X87Instr → Bool
def X87Numeric.clearCodes : X87Numeric → Sem Unit
def X87Numeric.exec : X87Numeric → Sem Unit
def X87Numeric.memory : X87Numeric → Option Address
def X87Numeric.stops : X87Numeric → List FloatException
def X87Numeric.undefineCodes : X87Numeric → Sem Unit
end X86.Insn
FENI, FDISI and FSETPM are obsolete and do nothing. -/
module
namespace X86.Insn
open Extended (indefinite)
open Sem
public import X86.Arith.Scalar
public import X86.Insn.X87.Arithmetic
public import X86.Insn.X87.Environment
public import X86.Insn.X87.LoadStore
public import X86.Insn.X87.Wait
