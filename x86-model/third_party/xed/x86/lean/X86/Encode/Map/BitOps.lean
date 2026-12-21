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

public import X86.Encode.GeneralField

/-! Forms of bit tests, scans, counts and fields, SETcc and CRC32.

Modified from the data files of Intel XED, Copyright (c) 2016-2024 Intel Corporation (NOTICE). -/

@[expose] public section
namespace X86.Encode
open Insn Decode

/-- `code` is the legacy opcode and `moved` the promoted one. -/
def count (code moved : Nat) (f : Feature) (x : List Operands) : FlagEffect → List Form
  | .set => op code [.mandatory .pF3, .has f] x ++ promoted moved [.has f] (x ++ [flagEffect .set])
  | .keep => promoted moved [.has f] (x ++ [flagEffect .keep])

def blsPlace : BlsOp → Nat
  | .blsr => 1
  | .blsmsk => 2
  | .blsi => 3

def bitOpsForms : BitOps → List Form
  | .bt sz base offset =>
    op 0x0FA3 [] [opSize sz, rm base, regSource offset] ++
