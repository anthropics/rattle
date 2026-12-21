












    consume .lock
    mayRejectUnless .lockedCr8WithRex ((← head).r == 0)
    pure (regOf (← modrm) + 8)
  else regNumber
  if (← head).lock && (← has .altMovCr8) then do
  if (← head).vvvv == 8 && !(← in64BitMode) then amdMayIgnore .vzeroupperField .vvvv else pure ()
  mayRejectUnless .msrImmediateW (!(← head).w)
  orInvalid (List.lookup (← controlNumber) [(0, .cr0), (2, .cr2), (3, .cr3), (4, .cr4), (8, .cr8)])
  pure .vzeroupper
  require (!(← head).w || (← head).encoding == .evex)
-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-! Readers that only a few x87 and system instructions use. -/
/-- APX 6.49 and 6.71 neither allow nor refuse EVEX.W. -/
/-- LOCK can stand in for REX.R. APM 3 MOV CRn. -/
/-- Outside 64-bit mode, some AMD processors ignore the top bit of `vvvv` here. -/
@[expose] public section
def checkMsrImmW : DecodeM Unit := do
def controlNumber : DecodeM Nat := do
def controlReg : DecodeM ControlReg := do
def debugReg : DecodeM (Bits 3) := belowEight regNumber
def modeSize : DecodeM Size32Up := do pure (if ← in64BitMode then .b64 else .b32)
def stackPos : DecodeM StackPos := do return ⟨← threeBits 0⟩
def x87Layout : DecodeM X87Layout := do return if (← opSize) == .b16 then .b16 else .b32
def x87Opcode : DecodeM (Bits 11) := do return (← head).opcode.zext 3 ++ (← modrm)
def zeroUpper : DecodeM StateInstr := do
end X86.Decode
module
namespace X86.Decode
open Insn DecodeM Field
public import X86.Decode.Field
public import X86.Syntax.Instr
