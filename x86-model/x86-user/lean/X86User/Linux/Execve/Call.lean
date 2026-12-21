-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
module

public import X86User.Linux.Return
public import X86User.Linux.Execve.Loaded

/-! `execve`. -/

@[expose] public section
namespace X86.User.Linux

/-- An aligned pointer is one load, so others may change it between reads. -/
def readPointer (a : U64) (k : Nat) : M U64 := do
  let copy := if a.field 0 3 == 0 then readNow else pinRead
  pure (u64At (← copy (a + Bits.ofNat 64 (8 * k)) 8) 0)

def countPointers (a : U64) (seen : Nat) : (left : Nat) → M Nat
  | .zero => pure seen
  | .succ left => do
    match (← readPointer a seen) == 0#64 with
    | true => pure seen
    | false => countPointers a (seen + 1) left

/-- The number of pointers before a null one, cut at a number that Linux refuses. -/
def countArgv (a : U64) : M Nat :=
  if a == 0#64 then pure 0 else countPointers a 0 (MAX_ARG_STRINGS + 1)

/-- Linux reads the first `count` pointers again, from the last, each followed by its string, which
is cut at a length that Linux refuses. -/
def pinStrings (a : U64) (later : List (List Byte)) : (count : Nat) → M (List (List Byte))
  | .zero => pure later
  | .succ k => do pinStrings a ((← pinString (← readPointer a k) [] MAX_ARG_STRLEN) :: later) k

/-- The decimal digits of a number that has at most this many. -/
def decimal (n : Nat) : (places : Nat) → List Byte
  | .zero => []
  | .succ places =>
    (if n <ᵇ 10 then [] else decimal (n / 10) places) ++ [Bits.ofNat 8 (48 + n % 10)]

/-- "/dev/fd/" -/
def devFd : List Byte := [slash, 0x64#8, 0x65#8, 0x76#8, slash, 0x66#8, 0x64#8, slash]

/-- The name that Linux gives the file. `more` is empty for `execve`, and for `execveat` starts with
a descriptor of 32 bits, which has up to ten digits. -/
def execPath (name : List Byte) : (more : List U64) → List Byte
  | [] => name
  | dirfd :: _ =>
    if dirfd == AT_FDCWD || name.head? == some slash then name
    else devFd ++ decimal dirfd.toNat 10 ++ if name.isEmpty then [] else slash :: name

/-- Unless loading fails, a sole thread hands on no descriptor that is surely closed or marked
close-on-exec, but perhaps one for the file. -/
def State.handsOn (x : State) : OrError Executable → Bool
  | .error number => validErrno number
  | .ok y =>
    let stays := fun n => (x.fdState n != .free && (x.fdInfo n).cloexec != some true)
      || y.auxv.contains (AT_EXECFD, Bits.ofNat 64 n)
    x.tasks.length != 1 || y.fails || y.descriptors.all stays

/-- The real user and group stay. -/
def fitsIds (old : Attrs) : OrError Executable → Bool
  | .error _ => true
  | .ok y => old.afterExec.agree (.inAuxv y.auxv)

/-- A signal may cut the call. -/
def sendExec (i : Nat) (path : List Byte) (args env : List (List Byte)) (more : List U64)
    (valid : OrError Executable → Bool) : M (Option (OrError Executable)) := do
  let x ← getModifyState (expose i)
  let fits := fun a => valid a && x.handsOn a && fitsIds (x.task i).attrs a
  match ← askWorld (.execve path args env more false) fits (·.signalPending i) with
  | some a => pure (some a)
  | none => do
    modifyState (setSigpending i)
    askWorld (.execve path args env more true) fits (·.dying)

def askExec (i : Nat) (path : List Byte) (args env : List (List Byte)) (more : List U64)
    (fits : OrError Executable → Bool) : M Executable := do
  let a ← failOrSend (.execve path args env more false) isFailure
    (sendExec i path args env more fits)
  orFail (a.getD (.error EINTR))

def State.inExec (x : State) : Bool := x.groupExit.any (·.nextProgram.isSome)

/-- Linux knows the signals of POSIX timers by their code alone. -/
def withoutTimers (pending : List SigInfo) : List SigInfo :=
  pending.filter (·.code != some SI_TIMER)

/-- Once alone, the caller takes the number of the process. -/
def becomeLeader (i : Nat) (x : State) : State :=
  let pending := x.pending.map fun g => { g with target := x.pid }
  if x.inExec && x.tasks.length == 1 then
    updateTask i (fun t => { t with tid := x.pid }) { x with pending := pending, lastMasks := [] }
  else x

/-- How thread `i` launches the next program. In secure mode the limit on the stack is capped. -/
def State.nextLaunch (x : State) (i : Nat) (g : NextProgram) : Launch :=
  let capped := g.auxv.contains (AT_SECURE, 1#64) && Bits.ult STK_LIM x.stack.limit
  let ignores := fun signo => (x.actions.get signo).handler == SIG_IGN
  { path := g.path, args := g.args, env := g.env
    stackLimit := if capped then STK_LIM else x.stack.limit, auxv := g.auxv
    blocked := g.blocked, seccomp := (x.task i).seccomp, interpreter := .ofList g.interpreter
    ignored := sigset ((List.range' 1 SIGRTMAX).filter ignores), fixedLayout := g.fixedLayout
    descriptors := g.descriptors, lowestFds := x.lowestFds
    fdLimit := x.fdLimit.map (Bits.ofNat 64), refusals := x.refusals, keepsIds := x.keepsIds }

/-- The loaded state `new` takes the place of the current process, in unused frames. It keeps the
number, a kill, and the pending signals except those of POSIX timers. A stop under way is lost, and
the thread may have been woken for a signal that is gone. -/
def stateAfterExec (i : Nat) (new x : State) : State :=
  pruneCache { new with
    frames := { x.frames with nextFrame := x.nextFrame + new.nextFrame }
    vm := new.relocate x.nextFrame
    pid := x.pid, isRoot := x.isRoot, groupExit := x.groupExit.filter (·.nextProgram.isNone)
