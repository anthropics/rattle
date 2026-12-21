













      effect.write (.exact fun f => op.flags a x f)
    [.pf, .af, .zf, .sf] u [a, b]
    dst.modifyWithFlags (fun a => op.apply a) fun a x =>
    dst.write size.size (← lowProduct effect (← readGpr size.size dst.left) (← src.read))
    dst.write size.size x
    effect.write (productFlags (sign.pick .mul .imul) a b (sign.overflows size.bits product))
    effect.write (undefinedFlags (sign.pick .div .idiv) [a, Bits.zext (size.bits + size.bits) b])
    let a := (← readReg (upperHalf size)) ++ (← readGpr size .rax)
    let a ← operands.dest.modify fun a => op.apply carry a b
    let a ← readGpr .b8 .rax
    let a ← readGpr .b8 .rax
    let a ← readGpr size .rax
    let a ← readGpr size.size dst.left
    let b ← operands.readSource
    let b ← operands.readSource
    let b ← src.read
    let b ← src.read
    let b ← src.read
    let carry := (← regs).flags.cf
    let carry ← result.carries
    let correction := (if low then 0x06#9 else 0#9) + (if high then 0x60#9 else 0#9)
    let dividend := sign.magnitude (2 * size.bits + 1) a
    let divisor := sign.magnitude (2 * size.bits + 1) b
    let flags := (← regs).flags
    let high := 0x99 <ᵇ a.toNat || (← regs).flags.cf
    let low ← lowDigitCarries
    let old ← readGpr .b16 .rax
    let product := sign.product a b
    let product := Sign.unsigned.product (← readGpr size.size .rdx) (← src.read)
    let quotient := negateIf (sign.negative a != sign.negative b) (dividend / divisor)
    let remainder := negateIf (sign.negative a) (dividend % divisor)
    let x := CarryOp.adc.apply (op.read flags) a b
    let x := result.apply (Bits.zext 9 a) correction
    operands.dest.modifyWithFlags (fun a => op.apply a b) fun a x => effect.write (op.flags a b x)
    raiseIf (b.toNat == 0 || sign.overflows size.bits quotient) .divideError
    raiseIf (base == 0#8) .divideError
    setDigits .aam base (a / base) (a % base)
    setFlag op.flag (addFlags a b x flags).cf
    setFlags fun f => op.flags a b (op.apply carry a b) f
    setFlags fun f => { f with cf := carry, af := carry }
    setFlags fun f => { resultFlags (Bits.zext 8 x) f with cf := high || Bits.msb x, af := low }
    undefine (result.pick .aaa .aas) [old] [.pf, .zf, .sf, .of]
    undefine (result.pick .daa .das) [a] [.of]
    writeGpr .b16 .rax ((← result.digits carry) &&& 0xFF0F#16)
    writeGpr .b8 .rax (Bits.zext 8 x)
    writeGpr size .rax (Bits.slice product 0 size.bits)
    writeGpr size .rax (Bits.zext size.bits quotient)
    writeGpr size.size dst (← lowProduct effect (← src.read) factor)
    writeGprPair size.size high low product
    writeReg (upperHalf size) (Bits.slice product size.bits size.bits)
    writeReg (upperHalf size) (Bits.zext size.bits remainder)
    { f with of := g.of, sf := g.sf, zf := g.zf, cf := g.cf, pf := g.cf, af := false })
  (logicFlags ((← left.read) &&& (← right.read))).write
  .leaving (fun f => { f with cf := overflows, of := overflows })
  .leaving (fun f => { resultFlags x f with cf := false, of := false }) [.af] .logic [x]
  comparison
  effect.write (productFlags .imul a b (Sign.signed.overflows n product))
  let a ← p.left.read
  let b ← p.readRight
  let holds := g.cond.holds (← regs).flags
  let product := Sign.signed.product a b
  pure (Bits.slice product 0 n)
  setFlags (compareFlags a b)
  when (!holds) (setFlags fun f =>
  | .aad base => do setDigits .aad base 0#8 ((← readReg (.high .ah)) * base + (← readGpr .b8 .rax))
  | .aam base => do
  | .add => .exact (addFlags a b x)
  | .adx op size dst src => do
  | .alu op _ operands effect => do
  | .and | .or | .xor => logicFlags x
  | .asciiAdjust result => do  -- AAA AAS
  | .b8 => .high .ah
  | .ccmp guard _ p => guard.over (comparePair p)
  | .cmp _ p => comparePair p
  | .ctest guard _ left right => guard.over (testPair left right)
  | .decimalAdjust result => do  -- DAA DAS
  | .div sign size src effect => do  -- DIV IDIV
  | .imul size dst src effect => do
  | .imulImm size dst src factor effect => do
  | .imulzu dst src factor effect => do writeGprZx dst (← lowProduct effect (← src.read) factor)
  | .mul sign size src effect => do  -- MUL IMUL
  | .mulx size high low src => do
  | .not _ dst => void (dst.modify fun a => ~~~a)
  | .sub => .exact (subFlags a b x)
  | .test _ left right => testPair left right
  | .unary op _ dst effect =>
  | .withCarry op _ operands => do
  | _ => .low .rdx
-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-! Binary and decimal arithmetic, logic and comparison. -/
/-- The operands are read even if the condition fails. APX 3.1.3.2.1. -/
/-- The upper half of a product or dividend. -/
@[expose] public section
def AluOp.flags (a b x : Bits n) : AluOp → FlagChange
def Arithmetic.run : Arithmetic → Sem Unit
def comparePair (p : TwoOperands size) : Sem Unit := do
def Guard.over (g : Guard) (comparison : Sem Unit) : Sem Unit := do
def logicFlags (x : Bits n) : FlagChange :=
def lowProduct (effect : FlagEffect) (a b : Bits n) : Sem (Bits n) := do
def productFlags (u : ChipResult) (a b : Bits n) (overflows : Bool) : FlagChange :=
def testPair (left : RegMem size) (right : RegImm size) : Sem Unit := do
def upperHalf : (size : Size) → Reg size
end X86.Insn
module
namespace X86.Insn
open Sem
public import X86.Insn.General.Decimal
public import X86.Insn.General.FlagChange
variable {n : Nat} {size : Size}
