-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
module

public import X86.Decode.Map.OneByte
public import X86.Decode.Map.X87Escape
public import X86.Decode.Map.Map0F
public import X86.Decode.Map.Map0F38
public import X86.Decode.Map.Map0F3A
public import X86.Decode.Map.Map4
public import X86.Decode.Map.Map5
public import X86.Decode.Map.Map6
public import X86.Decode.Map.Map7
public import X86.Decode.Unmodelled

/-! From bytes to an instruction: `48 01 C8` is `add rax, rcx`.
Bytes that fit no line are invalid, unless some processors run them or they may belong to an
extension that the model omits. -/

@[expose] public section
namespace X86
namespace Decode
open Insn DecodeM

def lines : List Line :=
  oneByteLines ++ x87EscapeLines ++ map0FLines ++ map0F38Lines ++ map0F3ALines ++
  map4Lines ++ map5Lines ++ map6Lines ++ map7Lines

/-- The lines that can fit each opcode byte. -/
def linesByByte : List (List Line) :=
  (List.range 256).map fun byte =>
    lines.filter fun l => l.first % 256 ≤ᵇ byte && byte <ᵇ l.first % 256 + l.count

def candidates (h : Head) (ls : List Line) : List (Variant × DecodeM Instr) :=
  let escape := h.opcodeKey / 256
  (ls.filter fun l => l.first / 256 == escape).flatMap fun l =>
    (l.variants.filter (·.encoding == h.encoding)).map fun v => (v, l.read)

def allHold : List When → DecodeM Bool
  | [] => pure true
  | c :: rest => do
    match ← c.holds with
    | true => allHold rest
    | false => pure false

/-- The choice under which zeroing is ignored. -/
def zeroingChoice : Instr → Choice
  | .opmask _ | .simdCompare _ | .simdShuffle (.vpshufbitqmb _)
  | .simdMove (.movHalfStore _ _ _ _ _) | .simdMove (.movntdq _ _ _) | .simdMove (.movntp _ _ _ _)
  | .simdMove (.pextr _ _ (.mem _) _ _) | .simdMove (.extractps _ (.mem _) _ _)
  | .simdMove (.movToInt _ _ (.mem _) _) => .storeEvexBitIgnored
  | _ => .zeroingIgnored

/-- Every prefix field that is set was used. Some AMD processors ignore zeroing if the instruction
takes no mask. AMD erratum 1339. -/
def allUsed (i : Instr) : DecodeM Unit := do
  let unused := (← state).unused
  if unused == [.z] then amdMayIgnore (zeroingChoice i) .z else require unused.isEmpty

def firstFit : List (Variant × DecodeM Instr) → DecodeM Instr
  | [] => invalid
  | (v, read) :: rest => do
    match ← allHold v.conditions with
    | false => firstFit rest
    | true => do
      change fun d => { d with tuple := v.tuple }
      let i ← read
      allUsed i
      pure i

def byLine : DecodeM Instr := do
  let h ← head
  firstFit (candidates h (linesByByte.getD h.opcode.toNat []))

/-! ## Bytes that fit no line, yet run on some processors -/

/-- Outside 64-bit mode the fifth bit of `vvvv` or of a vector index is invalid or ignored. -/
def checkHighRegister : DecodeM Unit := do
  if (← in64BitMode) || (← head).v4 == 0 then pure () else do
    amdMayIgnore .highVectorIgnored .v4
    changeHead fun h => { h with v4 := 0 }

/-- The line, but fitting only a register operand. -/
