










-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-! Error numbers. -/
/-! Results of a call that a signal cuts short. It starts again if no handler runs. -/
/-- Also after a handler with `SA_RESTART`. -/
/-- Also after any handler. -/
/-- It starts again as `restart_syscall`. -/
@[expose] public section
abbrev E2BIG : Errno := 7
abbrev EACCES : Errno := 13
abbrev EAGAIN : Errno := 11
abbrev EBADF : Errno := 9
abbrev EBUSY : Errno := 16
abbrev ECHILD : Errno := 10
abbrev EDEADLK : Errno := 35
abbrev EEXIST : Errno := 17
abbrev EFAULT : Errno := 14
abbrev EINTR : Errno := 4
abbrev EINVAL : Errno := 22
abbrev EIO : Errno := 5
abbrev ELOOP : Errno := 40
abbrev EMFILE : Errno := 24
abbrev ENFILE : Errno := 23
abbrev ENOENT : Errno := 2
abbrev ENOMEM : Errno := 12
abbrev ENOSPC : Errno := 28
abbrev ENOSYS : Errno := 38
abbrev ENOTSOCK : Errno := 88
abbrev EOPNOTSUPP : Errno := 95
abbrev EPERM : Errno := 1
abbrev ERESTART_RESTARTBLOCK : Errno := 516
abbrev ERESTARTNOHAND : Errno := 514
abbrev ERESTARTNOINTR : Errno := 513
abbrev ERESTARTSYS : Errno := 512
abbrev ESPIPE : Errno := 29
abbrev ESRCH : Errno := 3
abbrev ETIMEDOUT : Errno := 110
abbrev MAX_ERRNO : Errno := 4095
abbrev validErrno (number : Errno) : Bool := 0 <ᵇ number && number ≤ᵇ MAX_ERRNO
abbrev X86.User.Errno := Nat
end X86.User.Linux
module
namespace X86.User.Linux
public import X86.Base.Prelude
