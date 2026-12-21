-- Copyright (c) 2016 Intel Corporation
-- Copyright (c) 2019 Intel Corporation
-- Copyright (c) 2020 Intel Corporation
-- Copyright (c) 2021 Intel Corporation
-- Copyright (c) 2022 Intel Corporation
-- Copyright (c) 2023 Intel Corporation
-- Copyright (c) 2024 Intel Corporation
--
--   Licensed under the Apache License, Version 2.0 (the "License");
--   you may not use this file except in compliance with the License.
--   You may obtain a copy of the License at
--
--       http://www.apache.org/licenses/LICENSE-2.0
--
--   Unless required by applicable law or agreed to in writing, software
--   distributed under the License is distributed on an "AS IS" BASIS,
--   WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
--   See the License for the specific language governing permissions and
--   limitations under the License.
-- Modified by Anthropic, 2026-12-13
module

public import X86.Encode.SimdField

/-! Forms of instructions on AMX tiles.

Modified from the data files of Intel XED, Copyright (c) 2016-2024 Intel Corporation (NOTICE). -/

@[expose] public section
namespace X86.Encode
open Insn Decode

def tileOp (p : MandatoryPrefix) (code : Nat) (needs : List Feature) : List Operands → List Form :=
  vectorIf [.only64] p code [vex128 needs .w0]

def tileMove (p : MandatoryPrefix) (code : Nat) (f : Feature) : List Operands → List Form :=
  vectorIf [.only64, .memory] p code [vexOrApx [f] .w0]

def rowOp (p : MandatoryPrefix) (code : Nat) : List Operands → List Form :=
  vectorIf [.only64] p code [evex512 [.amxAvx512] .w0 .fullMem]

def multiplyAdd (x : List Operands) : TileProduct → List Form
  | .int8 .unsigned .unsigned => tileOp .np 0x0F385E [.amxTile, .amxInt8] x  -- TDPBUUD
  | .int8 .unsigned .signed => tileOp .p66 0x0F385E [.amxTile, .amxInt8] x  -- TDPBUSD
  | .int8 .signed .unsigned => tileOp .pF3 0x0F385E [.amxTile, .amxInt8] x  -- TDPBSUD
  | .int8 .signed .signed => tileOp .pF2 0x0F385E [.amxTile, .amxInt8] x  -- TDPBSSD
  | .tdpbf16ps => tileOp .pF3 0x0F385C [.amxTile, .amxBf16] x  -- TDPBF16PS
  | .tdpfp16ps => tileOp .pF2 0x0F385C [.amxTile, .amxFp16] x  -- TDPFP16PS
