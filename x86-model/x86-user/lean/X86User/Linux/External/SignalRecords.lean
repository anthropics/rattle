












      (bytes.drop y.1).take y.2.2 == (g.fields.toBytes.drop y.2.1).take y.2.2
      if r.thread == i then { r with taken := r.taken ++ taken.toList } else r }
      || ((timerOf g).isSome && reports bytes rest)
      || y.refuses a.result
    && (recordLayout g.signo (g.code.getD SI_USER)).all fun y =>
    && r.room.all (r.taken.countP (timerOf · == none) <ᵇ ·)
    ((y.readings.find? (·.thread == i)).getD new).fits y a || room.isNone || y.dying
    (c.interpret (onReply fun a y => admitIf (fits y) a (setReading i [] y)))
    (isRecord g bytes && reports (bytes.drop 128) rest)
    M SyscallReply :=
    readings := x.readings.map fun r =>
    || reports (if isErrno a.result then [] else (a.outputs.headD []).take a.result.toNat) r.taken
  ((x.since r.thread r.table).fdInfo r.fd).kind
  128 ≤ᵇ bytes.length && bytes.take 12 == (siginfoBytes g).take 12
  atRequest (setReading i [new])
  else if [SIGILL, SIGTRAP, SIGBUS, SIGFPE, SIGSEGV, SIGSYS].contains signo then []
  else if code == SI_SIGIO then poll
  else if code == SI_USER then sender
  else if code.msb then sender ++ value
  else if NSIGPOLL <ᵇ code.toNat then sender
  else if signo == SIGCHLD then (40, 8, 4) :: (56, 16, 16) :: sender else poll
  if code == SI_TIMER then (24, 0, 4) :: value
  let fits := fun (y : State) (a : SyscallReply) =>
  let new : Reading := ⟨i, fd, x.fds, room, []⟩
  let poll := [(20, 8, 4), (28, 0, 4)]
  let sender := [(12, 0, 8)]
  let value := [(44, 8, 4), (48, 8, 8)]
  r.kind x != some .signalfd
  x.readings.any fun r => r.thread == i && (r.kind x).all (· == .signalfd)
  { x with
  { x with readings := new ++ x.readings.filter (·.thread != i) }
  | [] => bytes.isEmpty
  | g :: rest =>
-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-! Reading signals from a descriptor. -/
/-- A read of a known `signalfd` gives the records of the signals taken. -/
/-- One record for each signal taken. That of a timer may be missing. -/
/-- The bytes start with the 128 of `signalfd_siginfo`. -/
/-- The kind of file, if that has held since the read began. -/
/-- The thread may be reading a `signalfd`, and has room left. -/
/-- Where details go: the offset in the record, that in `SigInfo.fields`, and the size. Those of
@[expose] public section
def isRecord (g : SigInfo) (bytes : List Byte) : Bool :=
def noteTaken (i : Nat) (taken : Option SigInfo) (x : State) : State :=
def Reading.fits (r : Reading) (x : State) (a : SyscallReply) : Bool :=
def Reading.kind (r : Reading) (x : State) : Option FileKind :=
def readingSignals (i fd : Nat) (x : State) (room : Option Nat) (c : M SyscallReply) :
def recordLayout (signo : Signo) (code : Bits 32) : List (Nat × Nat × Nat) :=
def reports (bytes : List Byte) : (taken : List SigInfo) → Bool
def setReading (i : Nat) (new : List Reading) (x : State) : State :=
def State.mayTake (x : State) (i : Nat) : Bool :=
end X86.User.Linux
faults are left out. -/
module
namespace X86.User.Linux
public import X86User.Linux.Descriptors
public import X86User.Linux.Signal.Pending
