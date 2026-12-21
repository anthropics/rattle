









































































        if t.mayBeClosed n then (c.seen.get n).unless .live else c.seen.get n }
      (.receive (.syscall call args cut) (fun a x => (admit a x).bind (orRefusal f a)) ready)
      ++ fdsInControl (bytes.drop (max 16 ((size + 7) / 8 * 8))) left
      else c }
      giveFds i first files x
      if (x.since i old).fdState n == .live then some cloexec else none
      if c.installsEarly then { c with overtaken := c.overtaken.cover first count (times c) }
      kind.field 0 32 == SOL_SOCKET && [SCM_RIGHTS, SCM_PIDFD].contains (kind.field 32 32)
      let files := numbers.zipIdx.map fun y => x.installed i old y.1 (new (x.since i old) y.2)
      seen := c.seen.cover first count fun n =>
      some (touch n { t with calls := t.calls.map (·.excuse n (c.overtaken.get n)) })
      { c with othersHeld := max c.othersHeld (total - c.holds) } }
      { t.files.info.get n with cloexec := cloexec n }
    && (c.work.alters n || (c.work.fillsAny && (t.slots.get n != .live || t.mayBeClosed n)))
    && (error <ᵇ ERESTARTSYS || ERESTART_RESTARTBLOCK <ᵇ error)
    && old.files.marks.get n == t.files.marks.get n && old.steady n == (finish i t).steady n
    (c : M SyscallReply) : M SyscallReply :=
    (if gives then (fdsIn ((bytes.take size).drop 16)).filter (· <ᵇ 2 ^ 31) else [])
    (if x.lowestFds then first else 2 ^ 31) (shown.map (·.1))) x
    (new : State → (place : Nat) → FdInfo) (shown : SyscallReply → Option (List Nat)) :
    c.overtaken.get n + (gone n && c.work.mayInstall (t.slots.get n)).toNat
    calls := (t.calls.foldr u.doubt new :: t.calls.map (u.doubt new)).map fun c =>
    calls := t.calls.map fun c =>
    else (r.1, r.2.filter (· != i)) :: settle done rest
    else admitIf (· <ᵇ 2 ^ 31) n (onFds (fun t => ((t.note file).replace i n).finish i) x)
    else if c.lost n then
    else if done && c.seen.get n == .free then .free else (t.slots.get n).unless .live
    else if t.mayBeClosed n then some { touch n t with reused := t.reused ++ [(n, t.closers n)] }
    else if t.slots.get n != .live then some (install n t)
    else none
    else spare != 0 && passesOver slots (spare - 1) (first + 1) count
    files.gives := t.files.gives.set new.1 (t.files.gives.get new.1 + 1)
    files.info := t.files.info.cover first (min count (t.files.top - first)) fun n =>
    files.info := t.files.info.set new.1 new.2
    files.marks := t.files.marks.cover first count (t.files.marks.get · + 1) }
    files.top := max t.files.top (new.1 + 1) }
    if !passesOver c.seen c.othersHeld first (n - first) then none
    if isErrno a.result then some (onFds (·.finish i) x)
    if r.2.contains i && !done.contains r.1 then settle (r.1 :: done) rest
    if slots.get first != .free then passesOver slots spare (first + 1) count
    if spared.contains n then t.slots.get n
    let close := FdTable.close i first count surely
    let file := x.installed i old n (new (x.since i old))
    let gives :=
    let kind := u64At bytes 8
    let known := x.tasks.length == 1 && a.result != negErrno EFAULT && y.lowestFds
    let limit := x.fdLimit.map fun old => if isErrno a.result then old else new
    let mark := FdTable.mark first count fun n =>
    let size := (u64At bytes 0).toNat
    let surely := (evenOnError && !x.refuses a.result) || !isErrno a.result
    M SyscallReply → M SyscallReply :=
    M SyscallReply → M SyscallReply :=
    M SyscallReply → M SyscallReply :=
    match shown a with
    Nat × FdInfo :=
    Option State :=
    request (I := interface)
    slots := t.slots.cover first count after, reused := settle i [] t.reused }
    some (onFds (fun t => (((t.call i).map (close t)).getD t).finish i) x)
    some (onFds (fun t => (if isErrno a.result then t else mark t).finish i) x)
    { c with
    { c with overtaken := c.overtaken.set n (c.overtaken.get n - 1) }
    { y with fdLimit := limit.filter fun _ => known }
    | none => some (onFds (fun t => t.noteUnseen.forget.finish i) x)
    | some numbers =>
    || x.fdLimit.all (· == (u64At bytes 0).toNat)) (written a) x)
  (f a x).or (admitIf (fun b => x.refuses b.result && b.outputs.all (·.isEmpty)) a x)
  (List.range (bytes.length / 4)).map fun k => (u64At bytes (4 * k)).field 0 32
  (n, (old.bind fun t => x.fds.map (t.installed i n file)).getD .unknown)
  (t.call i).all fun c => c.lost n || (c.installsEarly && regiven)
  (t.call i).bind fun c =>
  (t.reused.filter (·.1 == n)).length <ᵇ (t.closers n).length
  .of (.ofFn fun n => if same n then old.steady n else .unknown) t.files
  atRequest (onFds (FdTable.begin i work holds)) (c.interpret (onReply ends))
  atRequest ({ · with fdLimit := none }) (c.interpret (onReply fun a y => some (learn a y)))
  c.interpret (onReply fun a x => admitIf (fun bytes => isErrno a.result || bytes.isEmpty
  else c
  else if t.calls.any (·.installsEarly) then .unknown else t.slots.get n
  else if t.slots.get n == .live then if t.mayBeClosed n then .unknown else .live
  else install n (overtake n 1 (fun _ => true) t)
  else tryOnFds (fun t => (shown.foldr FdTable.note t).giveAll i
  else { file with cloexec := file.cloexec.filter fun _ => unmarked }
  if (t.call i).any (·.lost n) then touch n t
  if 2 ^ 31 ≤ᵇ n then .free else if x.lowestFds then s else s.unless .free
  if c.work.fillsAny && times ≤ᵇ c.overtaken.get n then
  if displaced i n old t then .unknown
  if shown.any fun y => 2 ^ 31 ≤ᵇ y.1 || x.fdLimit.any (· ≤ᵇ y.1) then none
  if t.calls.any (·.work.alters n) then .unknown
  if x.fdState n == .live then (x.fds.map (·.files.info.get n)).getD .unknown else .unknown
  isErrno result && refusals.contains error
  let after := fun n =>
  let error := errnoOf result
  let learn := fun (a : SyscallReply) (y : State) =>
  let new : FdCall := ⟨i, work, holds, 0, work.firstSeen t.slots, .const 0⟩
  let regiven := old.files.gives.get n != t.files.gives.get n && t.slots.get n != .free
  let s := (x.fds.map (·.slots.get n)).getD .unknown
  let same := fun n => old.files.gives.get n == t.files.gives.get n
  let spared := (t.reused.filter (·.2.contains i)).map (·.1)
  let times := fun (c : FdCall) n =>
  let total := (u.calls.map (·.holds)).sum
  let u := { t with calls := new :: t.calls }
  let unmarked := old.files.marks.get n == t.files.marks.get n
  let x ← get
  match (t.call i).map (·.work) with
  match c.work with
  match c.work with
  match c.work, other.work with
  match x.fds with
  onTable i (.closes first count) 0 fun a x =>
  onTable i (.marks first count) 0 fun a x =>
  onTable i (.replaces n) 1 fun a x =>
  onTable i work holds fun a x =>
  t.calls.any fun c => c.installsEarly
  x.fdState n == .free || (!takesPath && (x.fdInfo n).access == some O_PATH)
  { overtake first count (!spared.contains ·) t with
  { t with
  { t with
  { t with
  { t with
  { t with slots := f t.slots, calls := t.calls.map fun c => { c with seen := f c.seen } }
  { x with fds := old.bind fun t => x.fds.map (t.since i) }
  { x with fds := x.fds.or (some (.of (.const .unknown) (.of (.const .unknown) 0))) }
  | .ask (.send q g) k => .ask (.send q fun x => f (g x)) k
  | .ask q k => .ask q fun a => atRequest f (k a)
  | .closes _ _ => .const .free
  | .closes first count => first ≤ᵇ n && n <ᵇ first + count
  | .copies, .closes first count =>
  | .copies, _ => if other.installsEarly then { c with seen := c.seen.map (·.unless .free) } else c
  | .marks first count => first ≤ᵇ n && n <ᵇ first + count
  | .receive (.syscall call args cut) admit ready =>
  | .replaces _ => false
  | .replaces _ => true
  | .replaces number => n == number
  | .returns | .copies => false
  | .succ count =>
  | .succ left =>
  | .zero => []
  | .zero => true
  | [] => []
  | [], t => some (finish i t)
  | _ => .const .unknown
  | _ => c.holds != 0
  | _ => false
  | _ => false
  | _ => s != .live
  | _ => slots
  | _ => true
  | _, _ => c
  | done => done
  | n :: rest, t => (give i first n t).bind (giveAll first rest)
  | none => some x
  | q => request q
  | r :: rest =>
  | some (FdWork.copied slots) => slots
  | some t => (f t).map fun u => { x with fds := some u }
-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-! ## Around a call -/
/-! ## Closing and replacing -/
/-! ## Descriptors in buffers -/
/-! ## Files and marks -/
/-! ## New numbers -/
/-! ## Requests, and copies for a child -/
/-! ## The table of the current process -/
/-! The table of descriptors. A new one is the lowest free number (`give`), and a close frees it.
/-- `close` frees its number `evenOnError`, unless it may have been refused. `close_range` does
/-- A call that was overtaken `times` at the number shows it as new. That uses up the oldest of
/-- A call under way may have put another file at the number. -/
/-- A reply to a system call must also pass `f`, which may change the state, or be a refusal with no
/-- A reused number stays. Another is free if the call is `done` and it was not given meanwhile. -/
/-- An error from `refusals` that does not ask to start again. -/
/-- Another file may have taken the place of the one that the call installed. -/
/-- At most `spare` of these numbers are free. -/
/-- Calls of other threads may have read the old limit, so beside them it is lost. A fault may
/-- Calls under way may have installed a file at a number that is now closed or replaced. -/
/-- Four bytes each. -/
/-- It does not name the number at which it installs. -/
/-- It may change the file or mark at the number, which it does not free. -/
/-- More calls are closing the number than its reuses account for. Each frees it at most once. -/
/-- New numbers are below 2 ^ 31 and any known limit. Without `lowestFds` they may skip any. -/
/-- No negative number is open. -/
/-- No other process shares the table any more. -/
/-- Numbers have been given unseen. -/
/-- The call gets `n`, if it may. From `first` on, `n` skips no more numbers that stayed free during
/-- The call joins `FdTable.calls` at its request, and `ends` judges the reply. With no reply it
/-- The call may install a descriptor at a number in this state. -/
/-- The close by thread `i` accounts for the oldest reuse of each number that names it. -/
/-- The copy is complete. The descriptor for the child is still to come. -/
/-- The first request also has this effect. -/
/-- The number has been in use. -/
/-- The number is closed, or only names a path where the call needs more. -/
/-- The reply shows the new numbers, or `none` if it may hide some. -/
/-- The same state, but unknown if it is `lost`. -/
/-- Those in at most `left` control messages. Each starts with its length, level and type, and is
/-- Unknown unless state, file and mark are sure, whatever the calls under way have done. -/
/-- What a copy for a child can no longer be sure of, given the call `other`. -/
/-- What has held since `old`, as thread `i` sees it. -/
/-- What is sure of the file that the call installed. Linux marks numbers whether or not they are
/-- What it holds may be open before the reply. -/
/-- With the table as it has held since thread `i` began its call, with `old`. -/
@[expose] public section
acts at moments in between, so calls that overlap leave some numbers in doubt. -/
def atRequest (f : State → State) : M SyscallReply → M SyscallReply
def begin (work : FdWork) (holds : Nat) (t : FdTable) : FdTable :=
def call (t : FdTable) : Option FdCall := t.calls.find? (·.thread == i)
def changeAll (f : FdSlots → FdSlots) (t : FdTable) : FdTable :=
def close (first count : Nat) (done : Bool) (t : FdTable) (c : FdCall) : FdTable :=
def closers (t : FdTable) (n : Nat) : List Nat := (t.calls.filter (·.closes n)).map (·.thread)
def closingFds (i first count : Nat) (evenOnError : Bool) : M SyscallReply → M SyscallReply :=
def contested (t : FdTable) (n : Nat) : Bool :=
def copy (t : FdTable) (c : FdCall) : FdTable := begin i (.copied c.seen) c.holds (finish i t)
def displaced (n : Nat) (old t : FdTable) : Bool :=
def doubt (t : FdTable) (other c : FdCall) : FdCall :=
def FdCall.closes (c : FdCall) (n : Nat) : Bool :=
def FdCall.excuse (n times : Nat) (c : FdCall) : FdCall :=
def FdCall.installsEarly (c : FdCall) : Bool :=
def FdCall.lost (c : FdCall) (n : Nat) : Bool := c.overtaken.get n != 0
def fdsIn (bytes : List Byte) : List Nat :=
def fdsInControl (bytes : List Byte) : (left : Nat) → List Nat
def FdState.unless (s lost : FdState) : FdState := if s == lost then .unknown else s
def FdWork.alters (n : Nat) : FdWork → Bool
def FdWork.fillsAny : FdWork → Bool
def FdWork.firstSeen (slots : FdSlots) : FdWork → FdSlots
def FdWork.mayInstall (s : FdState) : FdWork → Bool
def finish (t : FdTable) : FdTable := { t with calls := t.calls.filter (·.thread != i) }
def forChild (t : FdTable) : FdSlots :=
def forget : FdTable → FdTable := changeAll (·.map (·.unless .free))
def gettingFdLimit (written : SyscallReply → List Byte) (c : M SyscallReply) : M SyscallReply :=
def give (first n : Nat) (t : FdTable) : Option FdTable :=
def giveAll (first : Nat) : List Nat → FdTable → Option FdTable
def giveFds (i first : Nat) (shown : NewFds) (x : State) : Option State :=
def givingFds (i : Nat) (work : FdWork) (holds first : Nat) (old : Option FdTable)
def install (n : Nat) (t : FdTable) : FdTable := { touch n t with slots := t.slots.set n .live }
def installed (n : Nat) (file : FdInfo) (old t : FdTable) : FdInfo :=
def isRefusal (refusals : List Errno) (result : U64) : Bool :=
def loseFiles (x : State) : State := { x with openFiles := x.openFiles.lose }
def mark (first count : Nat) (cloexec : Nat → Option Bool) (t : FdTable) : FdTable :=
def markingFds (i first count : Nat) (cloexec : Bool) (old : Option FdTable) :
def mayBeClosed (t : FdTable) (n : Nat) : Bool :=
def note (new : Nat × FdInfo) (t : FdTable) : FdTable :=
def noteUnseen (t : FdTable) : FdTable := { t with files.gives := t.files.gives.map (· + 1) }
def onFds (f : FdTable → FdTable) (x : State) : State := { x with fds := x.fds.map f }
def onReply (f : SyscallReply → State → Option State) : (q : KernelReq interface State) → M q.Ans
def onTable (i : Nat) (work : FdWork) (holds : Nat) (ends : SyscallReply → State → Option State)
def orRefusal (f : SyscallReply → State → Option State) (a : SyscallReply) (x : State) :
def overtake (first count : Nat) (gone : Nat → Bool) (t : FdTable) : FdTable :=
def ownFds (x : State) : State :=
def passesOver (slots : FdSlots) (spare first : Nat) : (count : Nat) → Bool
def replace (n : Nat) (t : FdTable) : FdTable :=
def replacingFd (i n : Nat) (old : Option FdTable) (new : State → FdInfo) :
def settingFdLimit (new : Nat) (c : M SyscallReply) : M SyscallReply := do
def settle (done : List Nat) : List (Nat × List Nat) → List (Nat × List Nat)
def since (old t : FdTable) : FdTable :=
def State.fdInfo (x : State) (n : Nat) : FdInfo :=
def State.fdState (x : State) (n : Nat) : FdState :=
def State.fdTop (x : State) : Nat := (x.fds.map (·.files.top)).getD 0
def State.installed (x : State) (i : Nat) (old : Option FdTable) (n : Nat) (file : FdInfo) :
def State.notFound (x : State) (n : Nat) (takesPath : Bool) : Bool :=
def State.refuses (x : State) (result : U64) : Bool := isRefusal x.refusals result
def State.since (x : State) (i : Nat) (old : Option FdTable) : State :=
def steady (t : FdTable) (n : Nat) : FdState :=
def touch (n : Nat) : FdTable → FdTable := changeAll fun s => s.set n ((s.get n).unless .free)
def tryOnFds (f : FdTable → Option FdTable) (x : State) : Option State :=
end FdTable
end X86.User.Linux
follow the change, and `forgetFds` may come meanwhile. An unknown limit stays unknown. -/
have freed it. -/
module
namespace FdTable
namespace X86.User.Linux
not. -/
open. -/
output. -/
padded to a multiple of 8. Negative numbers are errors. -/
public import X86User.Abi.Commands
public import X86User.Linux.Monad
stays. -/
That is all for calls that do not overlap. The table changes with requests and replies, but Linux
the call than other calls held. It is not live, unless it has changed hands since or a close may
those times, for each call that `fillsAny` and counted them all. -/
variable (i : Nat)
