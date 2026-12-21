-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
module

public import X86User.Linux.External.Marshal
public import X86User.Machine.World

/-! What a program prints, and a world that always accepts it.
A descriptor is only a number here, whatever it stands for at the time. -/

@[expose] public section
namespace X86.User.Linux

/-- The filter lets the call through, whatever its arguments. -/
def SeccompFilter.Passes (filter : SeccompFilter) (call : Sysno) : Prop :=
  ∀ args, filter call.number args = none

def writeCalls : List Sysno := [.write, .writev]

/-- One of these calls, on this descriptor. -/
def isCallOn (calls : List Sysno) (fd : U64) : Request → Bool
  | .syscall call (.value file :: _) _ => calls.contains call && file == fd
  | _ => false

/-- As `isCallOn`, for at least one byte. -/
def transfers (calls : List Sysno) (fd : U64) (q : Request) : Bool :=
  match q with
  | .syscall _ (_ :: .input contents :: _) _ => isCallOn calls fd q && contents.length != 0
  | .syscall _ (_ :: .output size :: _) _ => isCallOn calls fd q && size != 0
  | _ => false

def isTransfer (calls : List Sysno) (fd : U64) : Event interface → Bool
  | .request _ q | .reply _ q _ => transfers calls fd q
  | _ => false

/-- A call returns zero or an error. -/
def movedNothing : Event interface → Bool
  | .reply _ (.syscall _ _ _) a => a.result == 0#64 || isErrno a.result
  | _ => false

def raisedSignal : Event interface → Option Signo
  | .reply _ (.syscall _ _ _) a => a.signal
  | _ => none

