















      else if old != .pastEnd then old else if v.tracksFile then .normal else .lost)
      if old.settled == .normal && new.any (·.1 / pageBytes == source) then .lost else old)
      if pagesFor size ≤ᵇ source then .pastEnd
    && (prot.isNone || !s.whole || p.disjoint s.pages || (p.first == s.low && p.stop == s.top))
    && (x.dying || found == x.view i found.asked signo)
    ((x.nextSignal i (blockable (sigset [signo]))).filter (·.signo == signo)).map siginfoBytes⟩
    (frame * pageBytes + y.1 % pageBytes, y.2)
    (x.focus x.spaces (·.pid == id)).all fun y => calm != y.tasks.any (y.signalPending ·.thread)
    (x.focus x.spaces (·.threads.contains i)).all (·.mayShow (.of a size) prot)
    found.all ((switchTo i x).shows i signo) && (signo == 0 || (switchTo i x).mayTake i)
    if atOnce then woken else setSigpending i woken
    if x.rightsExact.get page then m.rights == found else hasFlags m.rights 0#64 found
    inFrames (fun source => followers.filterMap (·.frameOf file source)) new
    isFor (x.task i).tid g && g.processDirected == shared).map (·.signo)))
    let followers := x.pageCache ++ x.allFiles.filter (·.tracksFile)
    let found := (mappingOf given 0 .normal).rights
    let set := blockable (sigset [signo])
    let woken := { x with spuriouslyWoken := i :: x.spuriouslyWoken }
    onEachVm (setFilePageStates (fun v => v.file == file && !v.tracksFile) fun _ source old =>
    onEachVm (setFilePageStates (·.file == file) fun v source old =>
    onPid id (ifSignal g.signo fun x => postExternal g atOnce (setTimer timer state x))
    onProcessOf i (ifSignal signo fun x => noteTaken i (x.nextSignal i set) (dequeueSignal i set x))
    { x with lowestFds := false, fdLimit := none, openFiles := x.openFiles.lose }
    { x with spuriouslyWoken := if calm then [] else x.spuriouslyWoken }
  bytes.flatMap fun y => (frames (y.1 / pageBytes)).map fun frame =>
  if actionFinds a x then a.timings.map (applyAction a · x) else []
  if validSigno signo then f x else x
  let queue := fun shared => blockable (asked &&& sigset ((x.pending.filter fun g =>
  let s := x.stack
  match x.pages.get page, prot with
  p.toList.all (x.mayHave prot)
  x.tasks.any (·.thread == i) && found.blocked == (x.task i).blocked
  | .dropPick id, _ => onPid id unpick
  | .dropWakes id calm, _ => onPid id fun x =>
  | .dropWakes id calm, x =>
  | .expire id timer state g, atOnce =>
  | .fileAccess file _ new, _ =>
  | .fileAccess file _ new, x =>
  | .fileAccess file old _, x => inFrames (fun source => (x.pageCacheFrame file source).toList) old
  | .findPages _ _ _ _, _ | .unmodelled, _ => fun x => x
  | .findPages i a size prot, x =>
  | .forgetFds id, _ => onPid id fun x =>
  | .growStack i a, _ => onProcessOf i (onMm (extendStack (pageOf a)))
  | .lateEnd id, _ => onPid id ({ · with endsLate := true })
  | .pagingError _ signo _ _, _ => [SIGBUS, SIGSEGV].contains signo
  | .pagingError i signo code detail, _ => onProcessOf i (forceSignal i signo code detail)
  | .setTimer id timer state, _ => onPid id (setTimer timer state)
  | .signal _ _ | .expire _ _ _ _ | .spuriousWake _ => [false, true]
  | .signal id g, atOnce => onPid id (ifSignal g.signo (postExternal g atOnce))
  | .spuriousWake i, atOnce => onProcessOf i fun x =>
  | .take i _ signo, _ =>
  | .take i found signo, x =>
  | .truncate file size, _ =>
  | .wakeOrder _ threads, _ => threads.all fun j => threads.countP (· == j) == 1
  | .wakeOrder id threads, _ => onPid id ({ · with wakeFirst := threads })
  | _ => [false]
  | _, _ => []
  | _, _ => []
  | _, _ => true
  | none, none => true
  | none, some _ => !x.surelyUnmapped page && !x.mustFault .read (inBytes page)
  | some _, none => false
  | some m, some given =>
  ⟨(x.task i).blocked, asked, queue false, queue true,
-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-! What acts of the world do. -/
/-- A page is promised no more if it is cut off, or is written and may be a copy. -/
/-- An act with a number that is no signal does nothing. -/
/-- Bytes of a file, in the frames of their pages. -/
/-- In a dying process only the mask counts. -/
/-- Linux may have one such mapping at `p`, or a gap. A stack that is `whole` is one mapping. -/
/-- Linux may have the page mapped with these rights, or free. -/
/-- The values of `atOnce`: a signal may take effect as it arrives, and a wake may be over. -/
@[expose] public section
def actionFinds : WorldAction → State → Bool
def actionNext (a : WorldAction) (x : State) : List State :=
def actionReads : WorldAction → State → Bytes
def actionWrites : WorldAction → State → Bytes
def applyAction : WorldAction → (atOnce : Bool) → State → State
def ifSignal (signo : Signo) (f : State → State) (x : State) : State :=
def inFrames (frames : (source : Nat) → List Nat) (bytes : Bytes) : Bytes :=
def MmState.mayHave (x : MmState) (prot : Option U64) (page : Nat) : Bool :=
def MmState.mayShow (x : MmState) (p : PageRange) (prot : Option U64) : Bool :=
def State.shows (x : State) (i : Nat) (signo : Signo) (found : TaskView) : Bool :=
def State.view (x : State) (i : Nat) (asked : U64) (signo : Signo) : TaskView :=
def WorldAction.timings : WorldAction → List Bool
end X86.User.Linux
module
namespace X86.User.Linux
public import X86User.Linux.External.SignalRecords
public import X86User.Linux.Mm.FileMap
public import X86User.Linux.Mm.Stack
public import X86User.Linux.Signal.Pending
