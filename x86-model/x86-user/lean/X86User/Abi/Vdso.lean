-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
module

public import X86.Base.Bits
public import X86User.Abi.Sysno

/-! The names of the functions of the vDSO. -/

@[expose] public section
namespace X86.User.Linux

/-- "__vdso_" -/
def vdsoPrefix : List Byte := [0x5F#8, 0x5F#8, 0x76#8, 0x64#8, 0x73#8, 0x6F#8, 0x5F#8]
