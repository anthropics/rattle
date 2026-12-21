-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
module

public import X86User.Machine.Interface

/-! The numbers of `wait4` and `waitid`. -/

@[expose] public section
namespace X86.User.Linux

abbrev WNOHANG : U64 := 0x1#64
/-- `WSTOPPED` in `waitid`. -/
abbrev WUNTRACED : U64 := 0x2#64
abbrev WEXITED : U64 := 0x4#64
abbrev WCONTINUED : U64 := 0x8#64
abbrev WNOWAIT : U64 := 0x1000000#64
