











    (f.opcode == 0x63 || f.variant.conditions.contains (.modrm 0xF8))) ||
    [0x0F6E, 0x0F7E].contains f.opcode)
    some (((leastBytes rest).filter fun other => other.length <ᵇ bytes.length).getD bytes)
  (f.operands.size == some .b16 &&
  (f.rm.isMemory && f.variant.conditions.contains (.w .size64) &&
  (leastBytes ((fs.filter (!·.unusual)).filterMap write)).or (leastBytes (fs.filterMap write))
  [0, 1, 2].flatMap fun least => fs.filterMap (write least)
  best (Form.bytes 0 d) (forms i)
  everyWidth (Form.bytes · d) (forms i)
  | .amx i => amxForms i
  | .arithmetic i => arithmeticForms i
  | .bitOps i => bitOpsForms i
  | .branch i => branchForms i
  | .cache i => cacheForms i
  | .cet i => cetForms i
  | .confidential i => confidentialForms i
  | .crypto i => cryptoForms i
  | .exchange i => exchangeForms i
  | .far i => farForms i
  | .flag i => flagForms i
  | .mmxMove i => mmxMoveForms i
  | .move i => moveForms i
  | .opmask i => opmaskForms i
  | .port i => portForms i
  | .privileged i => privilegedForms i
  | .segment i => segmentForms i
  | .shift i => shiftForms i
  | .simdCompare i => simdCompareForms i
  | .simdConvert i => simdConvertForms i
  | .simdFloat i => simdFloatForms i
  | .simdInt i => simdIntForms i
  | .simdMath i => simdMathForms i
  | .simdMove i => simdMoveForms i
  | .simdShuffle i => simdShuffleForms i
  | .stack i => stackForms i
  | .state i => stateForms i
  | .string i => stringForms i
  | .svm i => svmForms i
  | .system i => systemForms i
  | .tsx i => tsxForms i
  | .uintr i => uintrForms i
  | .vmx i => vmxForms i
  | .wait i => waitForms i
  | .x87 i => x87Forms i
  | [] => none
  | bytes :: rest =>
-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-! From an instruction to bytes: `add rax, rcx` is `48 01 C8`. -/
/-- Each form with each width of displacement. Bytes may repeat. -/
/-- Forms that assemblers avoid outside 16-bit code: 16-bit MOVSXD and XBEGIN, and MOVQ with memory
/-- The bytes of each form that the dialect allows, with each width of displacement. The list may
/-- The first of the shortest. -/
/-- The shortest bytes, of a usual form if there is one. -/
/-- The shortest of the encodings without a forced displacement, preferring forms that assemblers
/-- The ways to write an instruction: one form for each decoder line that reads it, except a few
@[expose] public section
aliases that the encoder never writes. Among forms of equal length `encode` takes the first. -/
def best (write : Form → Option (List Byte)) (fs : List Form) : Option (List Byte) :=
def encode (d : Dialect) (i : Instr) : Option (List Byte) :=
def encodings (d : Dialect) (i : Instr) : List (List Byte) :=
def everyWidth (write : Nat → Form → Option (List Byte)) (fs : List Form) : List (List Byte) :=
def Form.unusual (f : Form) : Bool :=
def forms : Instr → List Form
def leastBytes : List (List Byte) → Option (List Byte)
end Encode
end X86
module
namespace Encode
namespace X86
open Decode Encode
open Insn Decode
public import X86.Encode.Map.Amx
public import X86.Encode.Map.Arithmetic
public import X86.Encode.Map.BitOps
public import X86.Encode.Map.Branch
public import X86.Encode.Map.CacheInstr
public import X86.Encode.Map.CetInstr
public import X86.Encode.Map.Confidential
public import X86.Encode.Map.Crypto
public import X86.Encode.Map.Exchange
public import X86.Encode.Map.FarInstr
public import X86.Encode.Map.FlagInstr
public import X86.Encode.Map.MmxMove
public import X86.Encode.Map.Move
public import X86.Encode.Map.Opmask
public import X86.Encode.Map.PortInstr
public import X86.Encode.Map.Privileged
public import X86.Encode.Map.SegmentInstr
public import X86.Encode.Map.Shift
public import X86.Encode.Map.SimdCompare
public import X86.Encode.Map.SimdConvert
public import X86.Encode.Map.SimdFloat
public import X86.Encode.Map.SimdInt
public import X86.Encode.Map.SimdMath
public import X86.Encode.Map.SimdMove
public import X86.Encode.Map.SimdShuffle
public import X86.Encode.Map.StackInstr
public import X86.Encode.Map.StateInstr
public import X86.Encode.Map.StringInstr
public import X86.Encode.Map.SystemInstr
public import X86.Encode.Map.TsxInstr
public import X86.Encode.Map.UintrInstr
public import X86.Encode.Map.Virtualization
public import X86.Encode.Map.WaitInstr
public import X86.Encode.Map.X87Instr
repeat bytes. Another dialect may decode them differently. -/
sign-extended, as the decoder returns it: address C0100000 in 32-bit code is FFFFFFFFC0100000. -/
the end of the instruction, so the length chosen changes what they reach. A displacement must be
through REX.W. -/
use, or `none` if the dialect has none. Offsets, as of a jump or a RIP-relative address, count from
