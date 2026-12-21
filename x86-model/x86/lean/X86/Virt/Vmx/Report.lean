






































                info := if told then (.addressSize, OperandInfo.sizeNumber size) :: info else [] }
      (.segment, a.seg.number)]
      ++ OperandInfo.origin a.origin))
      details := (← x.info.fields) ++ x.details })
      linear := x.linear, nextRip := some (← regs).rip
    ([(.isRegister, 0), (.addressSize, OperandInfo.sizeNumber a.addressSize),
    (if size == .b64 then [] else [(.tableSize, OperandInfo.sizeNumber size)]))
    pure [first, (extendedInfo, wide (← anyBits 64))]
    Sem ExitReport := do
    Sem Unit :=
    xs.foldl (fun v x => v.splice x.1.start (Bits.ofNat x.1.bits x.2)) old
    xs.foldl (fun v x => v.splice x.1.wideStart (Bits.ofNat x.1.wideBits x.2)) old
    { VmxExit.qualified code x.qualification with
  (start bits wideStart wideBits : Nat)
  /-- Other fields of the VMCS. -/
  details : VmcsFields
  else do pure (value (← anyWithin (bitsBelow 32)))
  else if (← cpu).vmx.hasField extendedInfo then do
  else pure [first]
  exitWith code (← x)
  first
  if (r.segment a.seg).usable || r.in64BitMode then do pure (value (← linearStart a))
  if g.vmcs.has c then exitAfter first code x else m
  if g.vmcs.has c then m else ud
  if xs.isEmpty then pure []
  info : OperandInfo
  let above ← if ← showsIf .vmxReportsFree (a.width != 64) then anyBits 64 else pure 0#64
  let first := (instructionInfo, narrow (← anyWithin (bitsBelow 32)))
  let hidden ← if r.in64BitMode then showsIf .unusableHidesAddress unusable else pure unusable
  let how := Bits.ofFlags 16 [(3, u.input), (4, u.string), (5, u.repeated), (6, u.immediate)]
  let la ← linearStart (.inReg seg pointer size)
  let narrow (old : Bits 64) :=
  let r ← regs
  let r ← regs
  let told := (← cpu).vmx.reportsStringPorts
  let unusable := !(r.segment seg).usable
  let wide (old : Bits 64) :=
  linear : Option (Bits 64)
  match a.origin with
  nothing.adding ((.isRegister, 1) :: OperandInfo.register .reg1 g)
  pure ((value (← displacement a)).adding
  pure ((← first).adding (OperandInfo.register .reg2 g))
  pure ((← first).adding [(.identity, n)])
  pure ((← numbered n (memory a)).adding
  pure { x with linear := if hidden then none else some la
  qualification : Bits 64
  setGuest { g with vmcs := g.vmcs.set field v }
  value (Bits.ofNat 64 (number + 16 * direction) ||| Bits.ofNat 64 g.number <<< 8)
  value (Bits.zext 64 (u.port.number ++ (how ||| Bits.ofNat 16 (u.port.bytes - 1))))
  vmExit (.vmx
  | .mem a => memory a
  | .reg _ g => pure (register g)
  | .regs _ _ => pure (above.splice 0 (Bits.zext a.width a.disp))
  | .regs b i => base b ++ index i
  | .rip => base none ++ index none
  | .rip => do pure (above.splice 0 (Bits.zext a.width (a.disp + (← regs).rip)))
  | _, .mem a => memory a
  | _, .reg (.high h) => pure (register h.gpr)
  | _, .reg (.low g) => pure (register g)
  | none => [(.noBase, 1)]
  | none => [(.noIndex, 1)]
  | some g => (.noBase, 0) :: register .base g
  | some i => (.noIndex, 0) :: (.scale, i.scale.shift) :: register .index i.reg
-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-! What an exit tells the host about an instruction. SDM 3C 30.2.1 and 30.2.5, APX 3.1.4.4.1. -/
/-- Bit 54 of IA32_VMX_BASIC promises the information. SDM 3D A.1. -/
/-- Bits that no entry sets are undefined. -/
/-- Exit in place of the instruction. -/
/-- MOV with CRn or DRn. `direction` is 0 for a write and 1 for a read. -/
/-- SGDT, SIDT, LGDT and LIDT are numbered from 0, as are SLDT, STR, LLDT and LTR. -/
/-- Where a fact goes in the instruction information, and in the wider field that APX adds. -/
/-- With the switch on, the faults of `first` and then the exit. -/
@[expose] public section
abbrev OperandInfo := List (InfoField × Nat)
def adding (x : ExitReport) (info : OperandInfo) : ExitReport := { x with info := info ++ x.info }
def addressSize : InfoField := ⟨7, 3, 2, 2⟩
def base : InfoField := ⟨23, 4, 32, 5⟩
def base : Option Gpr → OperandInfo
def displacement (a : Address) : Sem (Bits 64) := do
def exitAfter (first : Sem Unit) (code : Nat) (x : Sem ExitReport) : Sem Unit := do
def exitWith (code : Nat) (x : ExitReport) : Sem α := do
def fields (xs : OperandInfo) : Sem VmcsFields := do
def identity : InfoField := ⟨28, 2, 40, 2⟩
def index : InfoField := ⟨18, 4, 24, 5⟩
def index : Option Index → OperandInfo
def isRegister : InfoField := ⟨10, 1, 4, 1⟩
def memory (a : Address) : Sem ExitReport := do
def move (number direction : Nat) (g : Gpr) : ExitReport :=
def needing (c : VmxControl) (m : Sem Unit) : Sem Unit :=
def noBase : InfoField := ⟨27, 1, 11, 1⟩
def noIndex : InfoField := ⟨22, 1, 10, 1⟩
def nothing : ExitReport := value 0#64
def numbered (n : Nat) (first : Sem ExitReport) : Sem ExitReport := do
def operand : {sz : Size} → RegMem sz → Sem ExitReport
def operandSize : InfoField := ⟨11, 2, 5, 2⟩
def origin : AddrOrigin → OperandInfo
def page (a : Address) : Sem ExitReport := do
def port (u : PortUse) : ExitReport :=
def reg1 : InfoField := ⟨3, 4, 16, 5⟩
def reg2 : InfoField := ⟨28, 4, 40, 5⟩
def register (field : InfoField) (g : Gpr) : OperandInfo := [(field, g.number)]
def register (g : Gpr) : ExitReport :=
def runUnless (m : Sem Unit) (c : VmxControl) (first : Sem Unit) (code : Nat) (x : Sem ExitReport) :
def scale : InfoField := ⟨0, 2, 0, 2⟩
def second (g : Gpr) (first : Sem ExitReport) : Sem ExitReport := do
def segment : InfoField := ⟨15, 3, 7, 3⟩
def setField (field : Nat) (v : Bits 64) : Sem Unit :=
def sizeNumber (size : Size16Up) : Nat := size.bytes / 4
def string (x : ExitReport) (seg : Seg) (pointer : Gpr) (size : Size16Up) (info : OperandInfo) :
def table (n : Nat) (size : Size16Up) (a : Address) : Sem ExitReport := do
def tableSize : InfoField := ⟨11, 1, 5, 1⟩
def value (v : Bits 64) : ExitReport := ⟨v, none, [], []⟩
def wordDest : RegMem16 → Sem ExitReport
end ExitReport
end InfoField
end OperandInfo
end VmxGuest
end X86
module
namespace ExitReport
namespace InfoField
namespace OperandInfo
namespace VmxGuest
namespace X86
open Insn Sem Virt Vmcs
public import X86.Virt.Intercept
structure ExitReport where
structure InfoField where
variable {α : Type} (g : VmxGuest)
