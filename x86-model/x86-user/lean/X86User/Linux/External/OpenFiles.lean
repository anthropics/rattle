-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
module

public import X86User.Linux.External.FdPromises

/-! Flags, offsets, counts and `epoll` lists of files that only the process holds. A part is
checked or learnt only if no other call changed it meanwhile. -/

@[expose] public section
namespace X86.User.Linux

/-- How often the live number has been given. -/
def State.turn (x : State) (n : Nat) : Option Nat :=
  (x.fds.map (·.files.gives.get n)).filter fun _ => x.fdState n == .live

def State.holdsFile (x : State) (name : Nat) : Bool := (x.openFiles.files.get name).isSome

/-- The offset or count is no longer known. -/
def FileBody.blur : FileBody → FileBody
  | .offset _ => .offset none
  | .count _ semaphore => .count none semaphore
  | other => other

def FileBody.isList : FileBody → Bool
  | .watches _ _ _ => true
  | _ => false

/-- What a call does to the file at a number. `ends` gets the reply, the body before the call and
what is sure of the file now. It gives the file after the call, or refuses the reply. -/
structure FileUse where
  number : Nat
  (setsFlags moves releases : Bool)
  starts : OpenFile → OpenFile
  ends : Answered → FileBody → OpenFile → Option OpenFile

namespace FileUse
variable (n : Nat)

def atStart (f : OpenFile → OpenFile) : FileUse := ⟨n, false, false, false, f, fun _ _ => some⟩

/-- Others get hold of the file. -/
def shares : FileUse := atStart n ({ · with shared := true })

/-- The file gets a second number. -/
def copies : FileUse := atStart n ({ · with copied := true })

/-- Whoever polls a list holds its files meanwhile. -/
def lends : FileUse :=
  atStart n fun f => { f with copied := true, shared := f.shared || f.body.isList }

def closes : FileUse := { atStart n fun f => f with releases := true }

def onBody (starts : FileBody → FileBody)
    (ends : Answered → FileBody → OpenFile → Option FileBody) : FileUse :=
  { atStart n fun f => { f with body := starts f.body } with
    ends r old f := (ends r old f).map ({ f with body := · }) }

def moving (ends : Answered → OpenFile → Option FileBody) : FileUse :=
  { onBody n (fun b => b) fun r _ => ends r with moves := true }

/-! ## Flags -/

def onFlags (new : Option Nat → Option Nat) : FileUse :=
  { atStart n fun f => f with
    setsFlags := true
    ends r _ f := some { f with flags := if r.failed then f.flags else new f.flags } }

def setsBlocking (blocks : Bool) : FileUse :=
  onFlags n (·.map fun old =>
    (old &&& (SETFL_MASK - O_NONBLOCK)) + if blocks then 0 else O_NONBLOCK)

def getsFlags : FileUse :=
  { atStart n fun f => f with
    ends r _ f :=
      let shown := r.count &&& SETFL_MASK
      if r.failed then some f
      else admitIf (·.all (· == shown)) f.flags { f with flags := some shown } }

/-- Other than for files and sockets, only nonblocking calls give EAGAIN, and only blocking
ones are interrupted. -/
def waitsRightly (r : Answered) (f : OpenFile) : Bool :=
  (r.before.fdInfo n).kind.all [.named, .socket, .memfd].contains || f.flags.all fun flags =>
    r.result != negErrno (if flags &&& O_NONBLOCK == 0 then EAGAIN else ERESTARTSYS)

/-! ## Offsets and counts -/

def advanced (writes : Bool) (r : Answered) (f : OpenFile) : FileBody :=
  match f.body with
  | .offset position =>
    let appends := writes && f.flags.all (· &&& O_APPEND != 0)
    .offset ((position.filter fun _ => !appends).map (· + r.count))
  | other => other.blur

def transfers (writes : Bool) : FileUse :=
  moving n fun r f => admitIf (waitsRightly n r) f (advanced writes r f)

def blurs : FileUse := moving n fun _ f => some f.body.blur

def seeks : FileUse :=
  moving n fun r f =>
    match f.body with
    | .offset position =>
      let start :=
        if r.number 2 == SEEK_SET then some 0 else position.filter fun _ => r.number 2 == SEEK_CUR
      let lands := fun k => (k + r.number 1) % 2 ^ 64 == r.count
      if r.failed then some f.body else admitIf (·.all lands) start (.offset (some r.count))
    | other => some other

def isWait (r : Answered) : Bool := [negErrno EAGAIN, negErrno ERESTARTSYS].contains r.result

def reads : FileUse :=
  moving n fun r f =>
    match f.body with
    | .count value semaphore =>
      let got := (u64At (r.output 1) 0).toNat
      if isWait r then admitIf (waitsRightly n r f && ·.all (· == 0)) value f.body
      else if r.failed then some (if r.result == negErrno EFAULT then f.body.blur else f.body)
      else if semaphore then
        admitIf (got == 1 && · != some 0) value (.count (value.map (· - 1)) true)
      else admitIf (got != 0 && ·.all (· == got)) value (.count (some 0) false)
    | _ => admitIf (waitsRightly n r) f (advanced false r f)

def writes (fixed : Bool) : FileUse :=
  moving n fun r f =>
    match f.body with
    | .count value semaphore =>
      let sum := (value.filter fun _ => fixed).map (· + (u64At ((r.input 1).take 8) 0).toNat)
      if isWait r then admitIf (waitsRightly n r f && ·.all (2 ^ 64 - 1 ≤ᵇ ·)) sum f.body
      else if r.failed then some f.body
      else admitIf (·.all (· <ᵇ 2 ^ 64 - 1)) sum (.count sum semaphore)
    | _ => admitIf (waitsRightly n r) f (advanced true r f)

/-! ## Lists of `epoll` -/

/-- Entries that are gone stay while a wait is under way. -/
def prune (waits : CallCount) (list : List Watch) : List Watch :=
  list.filter (!·.gone || waits.begun != waits.done)

/-- The entries for the number that thread `i` names, which no other call changed if `calm`. The
file is surely `listed`, surely `unlisted`, or neither. A changed entry that equals a later one is
dropped. -/
def settle (i : Nat) (r : Answered) (calm : Bool) (entries : List Watch) : Option (List Watch) :=
  let turn := (r.before.turn (r.number 2)).filter fun _ => calm
  let name := turn.bind fun _ => r.before.openFiles.names.get (r.number 2)
  let others := entries.filter (·.adder != some i)
  let listed := turn.isSome && others.any fun w => !w.gone && w.turn == turn
  let unlisted := calm && others.all (·.gone)
  let fits :=
    if r.failed then
      !(listed && r.result == negErrno ENOENT) && !(unlisted && r.result == negErrno EEXIST)
    else !if r.number 1 == EPOLL_CTL_ADD then listed else unlisted
  let after := fun (w : Watch) =>
    if w.adder == some i then
      { w with
        turn := turn, file := name.filter r.before.holdsFile, adder := none, gone := r.failed }
    else if r.failed then w
    else { w with turn := none, gone := w.gone || (listed && w.turn == turn) }
  let once := fun w (rest : List Watch) =>
    if after w != w && rest.contains (after w) then rest else after w :: rest
  if fits || r.before.refuses r.result then some (entries.foldr once []) else none

def controls (i target : Nat) (event : List Byte) : FileUse :=
  let new : Watch :=
    ⟨target, none, none, (u64At event 0).field 0 32, (u64At event 4).toNat, some i, false⟩
  onBody n
    (fun
      | .watches list changes waits => .watches (if event.isEmpty then list else new :: list)
        (changes.set target ((changes.get target).begin 1)) waits
      | other => other)
    fun r old f =>
      match old, f.body with
