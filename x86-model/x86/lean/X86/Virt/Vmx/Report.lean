-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
module

public import X86.Virt.Intercept

/-! What an exit tells the host about an instruction. SDM 3C 30.2.1 and 30.2.5, APX 3.1.4.4.1. -/

@[expose] public section
namespace X86
open Insn Sem Virt Vmcs

/-- Where a fact goes in the instruction information, and in the wider field that APX adds. -/
structure InfoField where
  (start bits wideStart wideBits : Nat)

namespace InfoField
def scale : InfoField := ⟨0, 2, 0, 2⟩
def reg1 : InfoField := ⟨3, 4, 16, 5⟩
def addressSize : InfoField := ⟨7, 3, 2, 2⟩
def isRegister : InfoField := ⟨10, 1, 4, 1⟩
def operandSize : InfoField := ⟨11, 2, 5, 2⟩
def tableSize : InfoField := ⟨11, 1, 5, 1⟩
def segment : InfoField := ⟨15, 3, 7, 3⟩
def index : InfoField := ⟨18, 4, 24, 5⟩
def noIndex : InfoField := ⟨22, 1, 10, 1⟩
def base : InfoField := ⟨23, 4, 32, 5⟩
def noBase : InfoField := ⟨27, 1, 11, 1⟩
def reg2 : InfoField := ⟨28, 4, 40, 5⟩
def identity : InfoField := ⟨28, 2, 40, 2⟩
end InfoField

/-- Bits that no entry sets are undefined. -/
abbrev OperandInfo := List (InfoField × Nat)

namespace OperandInfo

def sizeNumber (size : Size16Up) : Nat := size.bytes / 4

def register (field : InfoField) (g : Gpr) : OperandInfo := [(field, g.number)]

def base : Option Gpr → OperandInfo
  | some g => (.noBase, 0) :: register .base g
  | none => [(.noBase, 1)]

def index : Option Index → OperandInfo
  | some i => (.noIndex, 0) :: (.scale, i.scale.shift) :: register .index i.reg
  | none => [(.noIndex, 1)]

def origin : AddrOrigin → OperandInfo
  | .rip => base none ++ index none
  | .regs b i => base b ++ index i

def fields (xs : OperandInfo) : Sem VmcsFields := do
  let narrow (old : Bits 64) :=
    xs.foldl (fun v x => v.splice x.1.start (Bits.ofNat x.1.bits x.2)) old
  let wide (old : Bits 64) :=
    xs.foldl (fun v x => v.splice x.1.wideStart (Bits.ofNat x.1.wideBits x.2)) old
  let first := (instructionInfo, narrow (← anyWithin (bitsBelow 32)))
  if xs.isEmpty then pure []
  else if (← cpu).vmx.hasField extendedInfo then do
    pure [first, (extendedInfo, wide (← anyBits 64))]
  else pure [first]

end OperandInfo

structure ExitReport where
  qualification : Bits 64
  linear : Option (Bits 64)
  info : OperandInfo
  /-- Other fields of the VMCS. -/
  details : VmcsFields

namespace ExitReport

def value (v : Bits 64) : ExitReport := ⟨v, none, [], []⟩

def nothing : ExitReport := value 0#64

def adding (x : ExitReport) (info : OperandInfo) : ExitReport := { x with info := info ++ x.info }

def displacement (a : Address) : Sem (Bits 64) := do
  let above ← if ← showsIf .vmxReportsFree (a.width != 64) then anyBits 64 else pure 0#64
  match a.origin with
  | .rip => do pure (above.splice 0 (Bits.zext a.width (a.disp + (← regs).rip)))
