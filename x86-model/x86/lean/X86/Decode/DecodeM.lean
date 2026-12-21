-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
module

public import X86.Config.Quirk
public import X86.Decode.Head

/-! Reading what follows the opcode. The ModRM byte and the address it starts are read when first
needed. A prefix field that no operand uses must be clear. -/

@[expose] public section
namespace X86.Decode
open Insn

inductive PrefixField | lock | x4 | vvvv | v4 | aaa | z | evexB | nd
  deriving DecidableEq

/-- The size of an EVEX memory operand, which scales a one-byte displacement. SDM 2A 2.7.5. -/
inductive TupleType
  /-- All, half or a quarter of the vector, or one broadcast lane. -/
  | full (laneBytes : Nat)
  | half (laneBytes : Nat)
  | quarter (laneBytes : Nat)
  /-- A part of the vector, with no broadcast. -/
  | fullMem | halfMem | quarterMem | eighthMem
  | bytes (n : Nat)
  /-- The whole vector, but 8 bytes at 128 bits. -/
  | movddup
  deriving DecidableEq

/-- The displacement is not scaled. -/
abbrev TupleType.unscaled : TupleType := .bytes 1

/-- The parts of an address. The index may number a general or a vector register. -/
structure ModrmAddress where
  ripRelative : Bool
  base : Option Gpr
  index : Option Nat
  scale : Scale
  disp : Bits 64

structure DecodeState where
  dialect : Dialect
  head : Head
  tuple : TupleType
  address : Option ModrmAddress
  unused : List PrefixField

def DecodeM (α : Type) : Type := DecodeState → Parser (α × DecodeState)

instance : Monad DecodeM where
  pure a := fun d => .ret (a, d)
  bind m f := fun d => (m d).bind fun x => f x.1 x.2

namespace DecodeM
variable {α : Type}

def state : DecodeM DecodeState := fun d => .ret (d, d)
def change (f : DecodeState → DecodeState) : DecodeM Unit := fun d => .ret ((), f d)
def parse (p : Parser α) : DecodeM α := fun d => p.bind fun a => .ret (a, d)
def invalid : DecodeM α := parse .invalid
def unmodelled : DecodeM α := parse .unmodelled
def mayReject (d : Choice) : DecodeM Unit := parse (.mayReject d (.ret ()))
def orLenient (d : Choice) (strict lenient : DecodeM α) : DecodeM α :=
  fun s => (strict s).orLenient d (lenient s)

def head : DecodeM Head := do return (← state).head
def dialect : DecodeM Dialect := do return (← state).dialect
def in64BitMode : DecodeM Bool := do return (← dialect).is64Bit
def amd : DecodeM Bool := do return (← dialect).cpu.hasQuirk .amdEncodings
def has (f : Feature) : DecodeM Bool := do return (← dialect).cpu.has f

def consume (f : PrefixField) : DecodeM Unit :=
  change fun d => { d with unused := d.unused.filter (· != f) }

def changeHead (f : Head → Head) : DecodeM Unit := change fun d => { d with head := f d.head }

def modrm : DecodeM Byte := do
  match (← head).modrm with
  | some m => pure m
  | none => do
    let m ← parse Parser.byte
    changeHead fun h => { h with modrm := some m }
    pure m

def isRegister : DecodeM Bool := do return modOf (← modrm) == 3

/-- EVEX's `b` bit on a register operand turns the length bits into a rounding mode. -/
def hasEmbeddedRounding : DecodeM Bool := do if (← head).evexB then isRegister else pure false

def require (ok : Bool) : DecodeM Unit := if ok then pure () else invalid

/-- A rule that processors that show `d` do not enforce. -/
def mayRejectUnless (d : Choice) (ok : Bool) : DecodeM Unit := if ok then pure () else mayReject d

def reservedIf (d : Choice) (b : Bool) : DecodeM Unit :=
  if b then parse (.reserved d (.ret ())) else pure ()

/-- Some AMD processors ignore the field, although it is set. -/
def amdMayIgnore (d : Choice) (f : PrefixField) : DecodeM Unit := do
  require (← amd)
  mayReject d
  consume f

def orInvalid : Option α → DecodeM α
  | some a => pure a
  | none => invalid

/-- `a`, `b`, `c` or `d`, chosen by the two bits of `x` that start at bit `lo`. -/
abbrev byTwoBits (x : Byte) (lo : Nat) (a b c d : α) : α := [a, b, c].getD (x.field lo 2) d

/-! ## Sizes -/

def addressSize : DecodeM Size16Up := do
  match (← head).prefix67, (← dialect).mode.codeSize with
  | false, sz => pure sz
  | true, .b32 => pure .b16
  | true, _ => pure .b32

def operand64 : DecodeM Bool := do return (← in64BitMode) && (← head).w
