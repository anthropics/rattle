















    extendRax sz dst half.size src ++ extend sz [regGpr dst, rm src] .signed half
    ifGpr (fun r => map4 0x0461 [.noRep, .has .movbe] [opSize sz, regGpr r, rmGpr dst]) src
    ifGpr (fun r => promotedMove c sz [regGpr r, nf, rmGpr dst]) src
    let parts := [opSize sz, regGpr src, mem dst]
    map4 0x0460 [.noRep, .has .movbe] [opSize sz, regGpr dst, rm src] ++
    map4 0x0461 [.noRep, .has .movbe] parts
    onlyIf (half == (halfOf sz).size && dst == .rax && src == .rax) (op 0x98 [] [opSize sz])
    onlyIf (sz == .b64) (op 0x63 [.only64, .w .w1] x) ++
    onlyIf (sz == .b8) (op 0xB0 [] [opcodeReg r, unsigned v]) ++
    op 0x0F38F0 [.noRep, .has .movbe, .memory] [opSize sz, regGpr dst, rm src] ++
    op 0x0F38F1 [.noRep, .has .movbe, .memory] parts ++
    op 0x0F40 [.has .cmov] [cond c, opSize sz, regGpr dst, rm src]
    op 0x0FBF [] (opSize sz :: x) ++ onlyIf (sz == .b16) (movsxd (opSize sz :: x))
    op 0x0FC3 [.mandatory .np, .has .sse2] [opSize32or64 sz, mem dst, regGpr src]
    op 0x63 [.amd, .only64, .w .w0, .memory] (opSize sz :: x) ++ movsxd (opSize sz :: x)
    op 0xC6 [.digit 0] [opSizeOrByte sz, rmOperands fullImm x]
    promotedMove c sz [regGpr dst, rm src] ++
    promotedMove c sz [regGpr other, nd, nf, vvvvGpr dst, rm src]
    shortMov sz x ++ op 0x88 [] [opSizeOrByte sz, rmOperands regSource x] ++ load sz x ++
    wide (fun s => op 0xB8 [] [opSize s, opcodeReg r, unsigned v]) sz
    withApx 0x0F38F8 0x04F8 [.mandatory .p66, .has .movdir64b] [regGpr dst, mem src]
    withApx 0x0F38F8 0x04F8 [.mandatory .pF2, .memory, .has .enqcmd] [regGpr dst, mem src]
    withApx 0x0F38F8 0x04F8 [.mandatory .pF3, .memory, .has .enqcmd] [regGpr dst, mem src]
    withApx 0x0F38F9 0x04F9 [.mandatory .np, .has .movdiri] [opSize32or64 sz, mem dst, regGpr src]
  onlyIf (sz == .b8) (map4 0x048A [.only64, .noRep, .w .w0, .has .movrs] x) ++
  op 0x0F1F conditions [memoryAt (.regs (some .rax) (some ⟨.rax, .x1⟩))]
  op 0x0F388A [.only64, .noRep, .has .movrs] x ++
  op 0x63 [.only64, .w .w0, .register] x ++ op 0x63 [.intel, .only64, .w .w0, .memory] x
  op 0x90 conditions [] ++ op 0x0F1F conditions [memoryAt (.regs (some .rax) none)] ++
  promoted 0x0440 [] (cond c :: opSize sz :: x)
  wide (fun _ => map4 0x048A [.only64, .noRep, .has .movrs] x) sz
  | .b16 => op 0x63 [.amd, .only64, .w .w0, .memory] (opSize .b16 :: x)
  | .bswap sz dst => op 0x0FC8 [] [opSize sz, opcodeGpr dst]
  | .cfcmovcc c sz (.select dst other src) =>
  | .cfcmovcc c sz (.toMem dst src) => promotedMove c sz [regGpr src, nf, mem dst]
  | .cfcmovcc c sz (.toReg dst src) =>
  | .cmovcc c sz (.inPlace dst) src =>
  | .cmovcc c sz (.into dst other) src => promotedMove c sz [regGpr other, nd, vvvvGpr dst, rm src]
  | .cwd sz => op 0x99 [] [opSize sz]  -- CWD CDQ CQO
  | .enqcmd .enqcmd dst src =>
  | .enqcmd .enqcmds dst src =>
  | .extend .signed sz dst half src =>
  | .extend .unsigned sz dst half src => extend sz [regGpr dst, rm src] .unsigned half
  | .lea sz dst src => op 0x8D [] [opSize sz, regGpr dst, mem src]
  | .mem _ _ => []
  | .mov sz x =>
  | .movbeLoad sz dst src =>
  | .movbeStore sz dst src =>
  | .movdir64b dst src =>
  | .movdiri sz dst src =>
  | .movnti sz dst src =>
  | .movrs sz dst src => movrs sz [opSizeOrByte sz, reg dst, mem src]
  | .nop => nops [] ++ nops [.mandatory .p66]
  | .reg dst src => op 0x8A [] [opSizeOrByte sz, reg dst, rmSource src]
  | .signed, .b16 =>  -- MOVSX MOVSXD
  | .signed, .b32 => extendDouble x sz
  | .signed, .b8 => op 0x0FBE [] (opSize sz :: x)  -- MOVSX
  | .ud2 => op 0x0F0B [] []
  | .unsigned, .b16 => op 0x0FB7 [] (opSize sz :: x)  -- MOVZX
  | .unsigned, .b32 => []
  | .unsigned, .b8 => op 0x0FB6 [] (opSize sz :: x)  -- MOVZX
  | .xlat s asz => op 0xD7 [] [dataSeg s, addressSize asz]
  | _, .reg (.low r) => forms r
  | _, _ => []
  | _, _ => []
  | _, _ => []
  | half, .reg (.low src) =>
  | sz =>
  | sz, .mem a (.reg (.low r)) => onlyIf (r == .rax) (op 0xA2 [] [opSizeOrByte sz, moffs a])
  | sz, .reg (.low r) (.mem a) => onlyIf (r == .rax) (op 0xA0 [.noRex2] [opSizeOrByte sz, moffs a])
  | sz, .reg r (.imm v) =>
--
--
--
--       http://www.apache.org/licenses/LICENSE-2.0
--   distributed under the License is distributed on an "AS IS" BASIS,
--   Licensed under the Apache License, Version 2.0 (the "License");
--   limitations under the License.
--   See the License for the specific language governing permissions and
--   Unless required by applicable law or agreed to in writing, software
--   WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
--   you may not use this file except in compliance with the License.
--   You may obtain a copy of the License at
-- Copyright (c) 2016 Intel Corporation
-- Copyright (c) 2019 Intel Corporation
-- Copyright (c) 2020 Intel Corporation
-- Copyright (c) 2021 Intel Corporation
-- Copyright (c) 2022 Intel Corporation
-- Copyright (c) 2023 Intel Corporation
-- Copyright (c) 2024 Intel Corporation
-- Modified by Anthropic, 2026-12-13
/-! Forms of data transfer.
/-- CBW, CWDE and CDQE. -/
/-- MOVSXD from 32 bits. From memory AMD reads 32 bits at every operand size. -/
/-- The forms of MOV with a bare address or a register in the opcode. -/
/-- The forms that apply when the operand is a register. -/
/-- With each width of displacement, these pad from 1 to 9 bytes, or to 2 in 16-bit code. -/
@[expose] public section
def extend (sz : Size16Up) (x : List Operands) : Sign → Size32Down → List Form
def extendDouble (x : List Operands) : Size16Up → List Form
def extendRax (sz : Size16Up) (dst : Gpr) : (half : Size) → RegMem half → List Form
def ifGpr (forms : Gpr → List Form) : {sz : Size} → RegMem sz → List Form
def load (sz : Size) : TwoOperands sz → List Form
def moveForms : Move → List Form
def movrs (sz : Size) (x : List Operands) : List Form :=
def movsxd (x : List Operands) : List Form :=
def nops (conditions : List When) : List Form :=
def promotedMove (c : Cond) (sz : Size16Up) (x : List Operands) : List Form :=
def shortMov : (sz : Size) → TwoOperands sz → List Form
end X86.Encode
Modified from the data files of Intel XED, Copyright (c) 2016-2024 Intel Corporation (NOTICE). -/
module
namespace X86.Encode
open Insn Decode
public import X86.Encode.GeneralField
