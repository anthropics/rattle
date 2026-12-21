-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
module

public import X86.Decode.Field
public import X86.Syntax.Instr

/-! Readers that only a few x87 and system instructions use. -/

@[expose] public section
namespace X86.Decode
open Insn DecodeM Field

def stackPos : DecodeM StackPos := do return ⟨← threeBits 0⟩

def x87Opcode : DecodeM (Bits 11) := do return (← head).opcode.zext 3 ++ (← modrm)

def x87Layout : DecodeM X87Layout := do return if (← opSize) == .b16 then .b16 else .b32

/-- Outside 64-bit mode, some AMD processors ignore the top bit of `vvvv` here. -/
def zeroUpper : DecodeM StateInstr := do
  if (← head).vvvv == 8 && !(← in64BitMode) then amdMayIgnore .vzeroupperField .vvvv else pure ()
  pure .vzeroupper
