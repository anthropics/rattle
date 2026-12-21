-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import X86User

/-! Loads `hello` and runs it up to its first system call.
In `../lean`: `lake env lean --run ../examples/Steps.lean`. -/
open X86 X86.User X86.User.Linux

def host := plainHost 0 .manual

def launch : Launch :=
  { path := [0x61], args := [[0x61]], env := [], stackLimit := 0x800000, auxv := []
    blocked := 0, ignored := 0, seccomp := .allowAll, interpreter := .ofList []
    fixedLayout := false, descriptors := [0, 1, 2], lowestFds := true, fdLimit := none
    refusals := [], keepsIds := true }

/-- One of the steps that the model allows, or none once the thread is in the kernel. -/
def pick (s : UserMachine interface State) : Option (UserMachineAction 0 interface State) :=
  match s.threads.get 0 with
  | .ready _ => some (.start 0 0 (host.systemRegs 0) .initial)
