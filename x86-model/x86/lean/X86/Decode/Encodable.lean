





-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-! The decoder as a function of bytes. Not every `Instr` has an encoding. -/
/-- Some bytes encode `i` on every processor with this dialect. A processor may also run
/-- The instruction that exactly these bytes surely encode. -/
@[expose] public section
def decodeBytes (d : Dialect) (bytes : List Byte) : Option Instr := (decode d).run bytes
def Instr.Encodable (d : Dialect) (i : Instr) : Prop := ∃ bytes, decodeBytes d bytes = some i
end X86
instructions whose only encodings depend on a choice. -/
module
namespace X86
open Decode
public import X86.Decode.Decoder
