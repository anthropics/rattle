


  --amx          offer the AMX instructions, if this processor has them
  --box DIR      the folder in which the program may write (default: none)
  --chip         give undefined results as measured on this kind of processor
  --count        print the number of steps of the first process at its end
  --cpus N       how many processors sched_getaffinity reports (default: 4, at most 8192)
  --net          let the program open sockets to other programs
  --seed N       the seed of scheduling, addresses, random bytes and undefined results (default: 1)
  --stack N      the stack limit in MiB (default: 8)
  --threads N    the most threads and vfork children that a process has at a time (default: 64)
  | "--boot" :: args => X86.Boot.main args
  | args => runCommand usage (Options.parse {} args)
" ++ X86.Boot.usage
-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-! `x86-run [OPTIONS] PROGRAM ARGS` runs a Linux program on the model, and
`x86-run --boot KERNEL [OPTIONS]` boots a kernel. -/
def main : List String → IO Unit
def usage : String := "usage: x86-run [OPTIONS] PROGRAM ARGS
import X86Run.Boot.Main
import X86Run.Run.Main
open X86.User.Runner
