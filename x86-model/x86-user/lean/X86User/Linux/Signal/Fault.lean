-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
module

public import X86User.Linux.Return

/-! Faults that become signals. -/

@[expose] public section
namespace X86.User.Linux

/-- The frame shows the vector, and an error code of zero unless `more` has another. -/
def signalFault (i : Nat) (u : UserRegs) (vector : Byte) (more : List (Nat × U64))
    (signo : Signo) (code : Bits 32) (address : U64) : M UserRegs := do
  let words := (Sigframe.trapno, vector.zext 64) :: (Sigframe.err, 0#64) :: more
  let trap := words.map fun x => (x.1, x.2.toBytes)
  modifyState (forceSignal i signo code (address.zext 256))
  deliver i trap fun _ => u

/-- A guard may count as mapped or not. The error code shows the access, and may also show a present
page (bit 0), a reserved bit (3) or a protection key (5). -/
def signalPageFault (i : Nat) (u : UserRegs) (la : U64) (kind : AccessKind) (x : MmState) :
    M UserRegs := do
  let access := Bits.ofFlags 64 [(2, true), (1, kind == .write), (4, kind == .execute)]
  let reason := access ||| ((← choose (.faultCode la)) &&& 0x29#64)
  let page := pageOf la
  let counts ← chance .countsAsMapped
  let mapped := (x.pages.get page).any fun m => m.state != .guard || counts
  let signal := signalFault i u 14#8 [(Sigframe.err, reason), (Sigframe.cr2, la)]
  if x.pastEof kind page then signal SIGBUS BUS_ADRERR la
  else signal SIGSEGV (if mapped then SEGV_ACCERR else SEGV_MAPERR) la

/-- A trap clears the resume flag, and #GP may. -/
def clearResume (u : UserRegs) : UserRegs :=
  { u with systemFlags.rf := false }

/-- INT3 has one byte, and INT 3 two. -/
