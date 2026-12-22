





  | .clc => op 0xF8 [] []
  | .cld => op 0xFC [] []
  | .cli => op 0xFA [] []
  | .cmc => op 0xF5 [] []
  | .lahf => op 0x9F [.has .lahf] [] ++ op 0x9F [.not64] []
  | .popf sz => op 0x9D [] [stackOpSize sz]
  | .pushf sz => op 0x9C [] [stackOpSize sz]
  | .sahf => op 0x9E [.has .lahf] [] ++ op 0x9E [.not64] []
  | .salc => op 0xD6 [.not64] []
  | .stc => op 0xF9 [] []
  | .std => op 0xFD [] []
  | .sti => op 0xFB [] []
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
/-! Forms of flag control.
@[expose] public section
def flagForms : FlagInstr → List Form
end X86.Encode
Modified from the data files of Intel XED, Copyright (c) 2016-2024 Intel Corporation (NOTICE). -/
module
namespace X86.Encode
open Insn Decode
public import X86.Encode.GeneralField
