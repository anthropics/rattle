-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
module

public import X86User.Linux.Descriptors
public import X86User.Linux.Signal.Pending

/-! Reading signals from a descriptor. -/

@[expose] public section
namespace X86.User.Linux

/-- Where details go: the offset in the record, that in `SigInfo.fields`, and the size. Those of
faults are left out. -/
def recordLayout (signo : Signo) (code : Bits 32) : List (Nat × Nat × Nat) :=
  let sender := [(12, 0, 8)]
  let value := [(44, 8, 4), (48, 8, 8)]
  let poll := [(20, 8, 4), (28, 0, 4)]
  if code == SI_TIMER then (24, 0, 4) :: value
  else if code == SI_SIGIO then poll
  else if code.msb then sender ++ value
  else if code == SI_USER then sender
  else if [SIGILL, SIGTRAP, SIGBUS, SIGFPE, SIGSEGV, SIGSYS].contains signo then []
  else if NSIGPOLL <ᵇ code.toNat then sender
  else if signo == SIGCHLD then (40, 8, 4) :: (56, 16, 16) :: sender else poll

/-- The bytes start with the 128 of `signalfd_siginfo`. -/
def isRecord (g : SigInfo) (bytes : List Byte) : Bool :=
  128 ≤ᵇ bytes.length && bytes.take 12 == (siginfoBytes g).take 12
    && (recordLayout g.signo (g.code.getD SI_USER)).all fun y =>
      (bytes.drop y.1).take y.2.2 == (g.fields.toBytes.drop y.2.1).take y.2.2

/-- One record for each signal taken. That of a timer may be missing. -/
def reports (bytes : List Byte) : (taken : List SigInfo) → Bool
  | [] => bytes.isEmpty
  | g :: rest =>
