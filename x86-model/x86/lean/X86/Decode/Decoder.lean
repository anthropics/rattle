


























      ((skipOperand ⟨d, h, .unscaled, none, []⟩).bind fun _ => .ret (.move .ud2))
      ([0xC8, 0xC9, 0xFA, 0xFB], .waitPrefixIgnored), ([0xD0, 0xD1], .xcrPrefixIgnored),
      ([0xEE, 0xEF], .pkruPrefixIgnored), ([0xFC], .clzeroPrefixIgnored),
      ([0xFD], .rdpruPrefixIgnored)]
      allUsed i
      change fun d => { d with tuple := v.tuple }
      fun x => .ret x.1
      let i ← read
      pure i
     (.nd, h.nd)]
     (.v4, h.v4 != 0), (.aaa, h.aaa != 0#3), (.z, h.z), (.evexB, h.evexB),
    (l.variants.filter (·.encoding == h.encoding)).map fun v => (v, l.read)
    (unlessOmitted (h.mayBeOmitted d.cpu) (decodeLenient ⟨d, h, .unscaled, none, h.setFields⟩)).bind
    .reserved .udSkipsOperand
    [(.lock, h.lock), (.x4, h.x4 != 0 && !h.rex2), (.vvvv, h.vvvv != 0),
    [0x10, 0x11, 0x2A, 0x2C, 0x2D, 0x51, 0x58, 0x59, 0x5A, 0x5C, 0x5D, 0x5E, 0x5F, 0xC2]
    amdMayIgnore .highVectorIgnored .v4
    changeHead fun h => { h with v4 := 0 }
    checkHighRegister
    let m := (← modrm).toNat
    let movesMask := h.pp == .pF3 && [0x0F3838, 0x0F3839].contains h.opcodeKey
    let own := [([0xCA, 0xCB, 0xD8, 0xD9, 0xDA, 0xDB, 0xDD, 0xDF], Choice.kernelPrefixIgnored),
    lines.filter fun l => l.first % 256 ≤ᵇ byte && byte <ᵇ l.first % 256 + l.count
    match ← allHold v.conditions with
    match ← c.holds with
    orLenient (← amdChoice) byLine onSomeAmd
    pure (((own.find? (·.1.contains m)).map (·.2)).getD .systemPrefixIgnored)
    pure (if movesMask then .storeEvexBitIgnored else .broadcastIgnored)
    | false => firstFit rest
    | false => pure false
    | true => allHold rest
    | true => do
  (List.range 256).map fun byte =>
  (ls.filter fun l => l.first / 256 == escape).flatMap fun l =>
  (start.bind (afterHead d)).upTo maxLength
  ({ x.1 with conditions := x.1.conditions ++ [.register] }, x.2)
  byLine
  changeHead fun h => { h with evexB := false }
  changeHead fun h => { h with prefix66 := false, rep := .none }
  consume .evexB
  else
  else if h.opcodeKey == 0x0F01 then do
  else pure .systemPrefixIgnored
  firstFit (candidates h (linesByByte.getD h.opcode.toNat []))
  h.encoding == .legacy && [0x0FB9, 0x0FFF].contains h.opcodeKey
  h.encoding == .vex && h.map == 1 && h.ll != 0#2 && scalar.contains h.opcode.toNat
  if (← head).evexB then withoutBroadcast else withoutPrefix
  if (← in64BitMode) || (← head).v4 == 0 then pure () else do
  if h.evexB then
  if h.isUdWithOperand then
  if unused == [.z] then amdMayIgnore (zeroingChoice i) .z else require unused.isEmpty
  let checked := do
  let escape := h.opcodeKey / 256
  let h ← head
  let h ← head
  let h ← head
  let i ← firstFit ((candidates h (linesByByte.getD h.opcode.toNat [])).map onRegister)
  let i ← orLenient .clwbUnderVex checked onSomeIntel
  let scalar := if h.pp.rep == .none then [0x2E, 0x2F] else
  let start := unlessOmitted d.cpu.hasLaterAvx10 (Head.parse d maxLength .empty)
  let unused := (← state).unused
  List.filterMap (fun (x : PrefixField × Bool) => if x.2 then some x.1 else none)
  map4Lines ++ map5Lines ++ map6Lines ++ map7Lines
  oneByteLines ++ x87EscapeLines ++ map0FLines ++ map0F38Lines ++ map0F3ALines ++
  pure (.cache (.clwb (← mem)))
  pure i
  pure i
  require ((← head).opcodeKey == 0x0F01 && (← head).mandatory != .np)
  require ((← head).opcodeKey == 0x0FAE && (← head).pp == .p66)
  require (broadcastBytes (← state).tuple).isSome
  require (← allHold [.intel, .has .clwb, .digit 6])
  require (← amd)
  reservedIf .scalarVexLength (← head).isLongScalar
  | (v, read) :: rest => do
  | .opmask _ | .simdCompare _ | .simdShuffle (.vpshufbitqmb _)
  | .simdMove (.movHalfStore _ _ _ _ _) | .simdMove (.movntdq _ _ _) | .simdMove (.movntp _ _ _ _)
  | .simdMove (.movToInt _ _ (.mem _) _) => .storeEvexBitIgnored
  | .simdMove (.pextr _ _ (.mem _) _ _) | .simdMove (.extractps _ (.mem _) _ _)
  | [] => invalid
  | [] => pure true
  | _ => .zeroingIgnored
  | c :: rest => do
-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-! ## Bytes that fit no line, yet run on some processors -/
/-! From bytes to an instruction: `48 01 C8` is `add rax, rcx`.
/-- AMD may ignore a 66, F2 or F3 prefix that selects no form of `0F 01`. -/
/-- AMD may ignore the broadcast bit on a register. AMD erratum 1339. -/
/-- CLWB under VEX or EVEX, which stands in for 66 and REX. Its other fields are ignored. -/
/-- Every prefix field that is set was used. Some AMD processors ignore zeroing if the instruction
/-- Outside 64-bit mode the fifth bit of `vvvv` or of a vector index is invalid or ignored. -/
/-- The choice under which `onSomeAmd` applies. -/
/-- The choice under which zeroing is ignored. -/
/-- The line, but fitting only a register operand. -/
/-- The lines that can fit each opcode byte. -/
/-- UD1 and UD0 act as UD2 with an operand. -/
/-- VEX.L is set on a scalar floating-point instruction of map 0F, other than an estimate. -/
@[expose] public section
Bytes that fit no line are invalid, unless some processors run them or they may belong to an
def afterHead (d : Dialect) (h : Head) : Parser Instr :=
def allHold : List When → DecodeM Bool
def allUsed (i : Instr) : DecodeM Unit := do
def amdChoice : DecodeM Choice := do
def byLine : DecodeM Instr := do
def candidates (h : Head) (ls : List Line) : List (Variant × DecodeM Instr) :=
def checkHighRegister : DecodeM Unit := do
def decode (d : Dialect) : Parser Instr :=
def decodeLenient : DecodeM Instr := do
def firstFit : List (Variant × DecodeM Instr) → DecodeM Instr
def Head.isLongScalar (h : Head) : Bool :=
def Head.isUdWithOperand (h : Head) : Bool :=
def Head.setFields (h : Head) : List PrefixField :=
def lines : List Line :=
def linesByByte : List (List Line) :=
def onRegister (x : Variant × DecodeM Instr) : Variant × DecodeM Instr :=
def onSomeAmd : DecodeM Instr := do
def onSomeIntel : DecodeM Instr := do
def withoutBroadcast : DecodeM Instr := do
def withoutPrefix : DecodeM Instr := do
def zeroingChoice : Instr → Choice
end Decode
end X86
extension that the model omits. -/
module
namespace Decode
namespace X86
open Decode
open Insn DecodeM
public import X86.Decode.Map.Map0F
public import X86.Decode.Map.Map0F38
public import X86.Decode.Map.Map0F3A
public import X86.Decode.Map.Map4
public import X86.Decode.Map.Map5
public import X86.Decode.Map.Map6
public import X86.Decode.Map.Map7
public import X86.Decode.Map.OneByte
public import X86.Decode.Map.X87Escape
public import X86.Decode.Unmodelled
takes no mask. AMD erratum 1339. -/
