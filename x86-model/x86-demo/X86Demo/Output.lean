
















      contents.take a.result.toNat
      movedNothing (.reply i q a) = false ∧ raisedSignal (.reply i q a) = none)
    (due : I.Request → Bool) : World I ω where
    (fun _ i q a _ => transfers writeCalls fd q →
    (transfers writeCalls fd)
    else []
    if writeCalls.contains call && file == fd && !isErrno a.result then
  describes _ _ := due
  Initial _ w := w = first
  input w _ := w
  match q with
  Moves _ _ _ _ := False
  ofReplies ()
  Replies := Replies
  Samples w _ _ _ w' := w' = w
  trace.all (isTransfer writeCalls 1#64) ∧ output 1#64 trace = text ∧ status = .exited 0#8
  trace.flatMap (bytesWritten fd)
  willMove _ _ := false
  willReply _ _ := due
  | .reply _ (.syscall _ _ _) a => a.result == 0#64 || isErrno a.result
  | .reply _ (.syscall _ _ _) a => a.signal
  | .reply _ (.syscall call (.value file :: .input contents :: _) _) a =>
  | .request _ q | .reply _ q _ => transfers calls fd q
  | .syscall _ (_ :: .input contents :: _) _ => isCallOn calls fd q && contents.length != 0
  | .syscall _ (_ :: .output size :: _) _ => isCallOn calls fd q && size != 0
  | .syscall call (.value file :: _) _ => calls.contains call && file == fd
  | _ => []
  | _ => false
  | _ => false
  | _ => false
  | _ => false
  | _ => none
  ∀ args, filter call.number args = none
-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-! What a program prints, and a world that always accepts it.
/-- A call returns zero or an error. -/
/-- A world that never acts: signals come only with replies, and mapped files do not change. It
/-- As `isCallOn`, for at least one byte. -/
/-- One of these calls, on this descriptor. -/
/-- The bytes that `write` and `writev` wrote, in the order of the replies, if the trace has no
/-- The bytes that a reply says were taken from a buffer. -/
/-- The filter lets the call through, whatever its arguments. -/
/-- The program has written `text` to standard output, shown nothing else, not even a sample, and
/-- Writes of some bytes to `fd` are sure to get a reply, which takes at least one byte and raises
@[expose] public section
`Request.changed`. -/
A descriptor is only a number here, whatever it stands for at the time. -/
def bytesWritten (fd : U64) : Event interface → List Byte
def isCallOn (calls : List Sysno) (fd : U64) : Request → Bool
def isTransfer (calls : List Sysno) (fd : U64) : Event interface → Bool
def movedNothing : Event interface → Bool
def output (fd : U64) (trace : List (Event interface)) : List Byte :=
def Prints (text : List Byte) (trace : List (Event interface)) (status : ExitStatus) : Prop :=
def raisedSignal : Event interface → Option Signo
def SeccompFilter.Passes (filter : SeccompFilter) (call : Sysno) : Prop :=
def transfers (calls : List Sysno) (fd : U64) (q : Request) : Bool :=
def World.ofReplies (first : ω) (Replies : ω → Nat → (q : I.Request) → I.Reply q → ω → Prop)
def World.reliableOutput (fd : U64) : World interface Unit :=
def writeCalls : List Sysno := [.write, .writev]
describes only the requests that are `due`, which are sure to get a reply. Any sample may come. -/
end Linux
end X86.User
exited with zero. -/
module
namespace X86.User.Linux
no signal. -/
open Linux
public import X86User.Linux.External.Marshal
public import X86User.Machine.World
variable {I : Interface} {ω : Type}
