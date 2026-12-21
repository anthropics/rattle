-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
module

public import X86.Insn.General.FlagChange
public import X86.Insn.General.Decimal

/-! Binary and decimal arithmetic, logic and comparison. -/

@[expose] public section
namespace X86.Insn
open Sem

variable {n : Nat} {size : Size}

def logicFlags (x : Bits n) : FlagChange :=
  .leaving (fun f => { resultFlags x f with cf := false, of := false }) [.af] .logic [x]

def AluOp.flags (a b x : Bits n) : AluOp → FlagChange
  | .add => .exact (addFlags a b x)
  | .sub => .exact (subFlags a b x)
  | .and | .or | .xor => logicFlags x

def comparePair (p : TwoOperands size) : Sem Unit := do
  let a ← p.left.read
  let b ← p.readRight
  setFlags (compareFlags a b)

def testPair (left : RegMem size) (right : RegImm size) : Sem Unit := do
  (logicFlags ((← left.read) &&& (← right.read))).write

/-- The operands are read even if the condition fails. APX 3.1.3.2.1. -/
def Guard.over (g : Guard) (comparison : Sem Unit) : Sem Unit := do
  let holds := g.cond.holds (← regs).flags
  comparison
  when (!holds) (setFlags fun f =>
    { f with of := g.of, sf := g.sf, zf := g.zf, cf := g.cf, pf := g.cf, af := false })

def productFlags (u : ChipResult) (a b : Bits n) (overflows : Bool) : FlagChange :=
  .leaving (fun f => { f with cf := overflows, of := overflows })
    [.pf, .af, .zf, .sf] u [a, b]

def lowProduct (effect : FlagEffect) (a b : Bits n) : Sem (Bits n) := do
  let product := Sign.signed.product a b
  effect.write (productFlags .imul a b (Sign.signed.overflows n product))
  pure (Bits.slice product 0 n)

/-- The upper half of a product or dividend. -/
def upperHalf : (size : Size) → Reg size
  | .b8 => .high .ah
  | _ => .low .rdx

def Arithmetic.run : Arithmetic → Sem Unit
  | .alu op _ operands effect => do
    let b ← operands.readSource
    operands.dest.modifyWithFlags (fun a => op.apply a b) fun a x => effect.write (op.flags a b x)
  | .withCarry op _ operands => do
    let carry := (← regs).flags.cf
    let b ← operands.readSource
    let a ← operands.dest.modify fun a => op.apply carry a b
    setFlags fun f => op.flags a b (op.apply carry a b) f
  | .adx op size dst src => do
