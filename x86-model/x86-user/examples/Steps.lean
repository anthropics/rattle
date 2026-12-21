




      | throw (.userError "no step")
    blocked := 0, ignored := 0, seccomp := .allowAll, interpreter := .ofList []
    fixedLayout := false, descriptors := [0, 1, 2], lowestFds := true, fdLimit := none
    if let .ready u := s.threads.get 0 then IO.println u.rip
    let some (_, next) := User.Interp.next x86Isa host.config linux s action
    let some action := pick s | break
    refusals := [], keepsIds := true }
    s := next
    some (.execute 0 ⟨0, (host.cfg.profile c).pick false, none, none⟩)
    some (.execute 0 ⟨0, false, s.mem.fetched (.thread 0) loc, none⟩)
    | throw (.userError "not loadable")
  if s.threads.get 0 matches .inKernel .. then IO.println "in the kernel"
  let bytes ← IO.FS.readBinFile "../examples/hello"
  let mut s := start
  let some start := load host.boot (.ofList (bytes.toList.map (·.toBitVec))) launch ⟨0, 1⟩
  match s.threads.get 0 with
  while true do
  { path := [0x61], args := [[0x61]], env := [], stackLimit := 0x800000, auxv := []
  | .ready _ => some (.start 0 0 (host.systemRegs 0) .initial)
  | .running .. => some (.execute 0 ⟨0, false, none, none⟩)
  | .running _ _ (.ask (.choice c) _) =>
  | .running _ _ (.ask (.fetch loc) _) =>
  | _ => none
-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-! Loads `hello` and runs it up to its first system call.
/-- One of the steps that the model allows, or none once the thread is in the kernel. -/
def host := plainHost 0 .manual
def launch : Launch :=
def main : IO Unit := do
def pick (s : UserMachine interface State) : Option (UserMachineAction 0 interface State) :=
import X86User
In `../lean`: `lake env lean --run ../examples/Steps.lean`. -/
open X86 X86.User X86.User.Linux
