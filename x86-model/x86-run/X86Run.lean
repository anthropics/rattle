-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import X86Run.Boot.Main
import X86Run.Run.Main

/-! `x86-run [OPTIONS] PROGRAM ARGS` runs a Linux program on the model, and
`x86-run --boot KERNEL [OPTIONS]` boots a kernel. -/
open X86.User.Runner

def usage : String := "usage: x86-run [OPTIONS] PROGRAM ARGS
  --box DIR      the folder in which the program may write (default: none)
  --seed N       the seed of scheduling, addresses, random bytes and undefined results (default: 1)
