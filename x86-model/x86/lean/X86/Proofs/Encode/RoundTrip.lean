-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
module

public import X86.Theory.Theorems
public import X86.Proofs.Encode.Portable
public import X86.Proofs.Encode.Forms.General
public import X86.Proofs.Encode.Forms.Arithmetic
public import X86.Proofs.Encode.Forms.X87
public import X86.Proofs.Encode.Forms.SimdMove
public import X86.Proofs.Encode.Forms.SimdInt
public import X86.Proofs.Encode.Forms.SimdShuffle
public import X86.Proofs.Encode.Forms.SimdFloat
public import X86.Proofs.Encode.Forms.SimdMath
public import X86.Proofs.Encode.Forms.SimdConvert
public import X86.Proofs.Encode.Forms.System
public import X86.Proofs.Encode.Lines.OneByte
public import X86.Proofs.Encode.Lines.X87Escape
public import X86.Proofs.Encode.Lines.Map0F
public import X86.Proofs.Encode.Lines.Map0F38
public import X86.Proofs.Encode.Lines.Map0F3A
public import X86.Proofs.Encode.Lines.Map4
public import X86.Proofs.Encode.Lines.Map5
public import X86.Proofs.Encode.Lines.Map6
public import X86.Proofs.Encode.Lines.Map7

/-! The round trip. -/

@[expose] public section
namespace X86
open Encode

theorem Encode.allForms : (i : Instr) → Good i (forms i)
  | .move i => decodes.move i
  | .exchange i => decodes.exchange i
  | .stack i => decodes.stack i
  | .bitOps i => decodes.bitOps i
  | .branch i => decodes.branch i
  | .far i => decodes.far i
  | .string i => decodes.string i
  | .port i => decodes.port i
  | .flag i => decodes.flag i
  | .segment i => decodes.segment i
  | .cache i => decodes.cache i
  | .arithmetic i => decodes.arithmetic i
  | .shift i => decodes.shift i
  | .x87 i => decodes.x87 i
  | .mmxMove i => decodes.mmxMove i
  | .simdMove i => decodes.simdMove i
  | .simdInt i => decodes.simdInt i
  | .simdCompare i => decodes.simdCompare i
  | .simdShuffle i => decodes.simdShuffle i
  | .opmask i => decodes.opmask i
  | .simdFloat i => decodes.simdFloat i
  | .simdMath i => decodes.simdMath i
  | .simdConvert i => decodes.simdConvert i
  | .crypto i => decodes.crypto i
  | .amx i => decodes.amx i
  | .state i => decodes.state i
  | .system i => decodes.system i
  | .privileged i => decodes.privileged i
  | .wait i => decodes.wait i
