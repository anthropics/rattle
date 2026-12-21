-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
module

public import X86.Base.Prelude

/-! Error numbers. -/

@[expose] public section

abbrev X86.User.Errno := Nat

namespace X86.User.Linux

abbrev EPERM : Errno := 1
abbrev ENOENT : Errno := 2
abbrev ESRCH : Errno := 3
abbrev EINTR : Errno := 4
abbrev EIO : Errno := 5
abbrev E2BIG : Errno := 7
abbrev EBADF : Errno := 9
abbrev ECHILD : Errno := 10
abbrev EAGAIN : Errno := 11
abbrev ENOMEM : Errno := 12
abbrev EACCES : Errno := 13
abbrev EFAULT : Errno := 14
abbrev EBUSY : Errno := 16
abbrev EEXIST : Errno := 17
