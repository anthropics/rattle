-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
module

public import X86User.Linux.External.SignalRecords
public import X86User.Linux.Mm.FileMap
public import X86User.Linux.Mm.Stack
public import X86User.Linux.Signal.Pending

/-! What acts of the world do. -/

@[expose] public section
namespace X86.User.Linux

/-- Bytes of a file, in the frames of their pages. -/
def inFrames (frames : (source : Nat) → List Nat) (bytes : Bytes) : Bytes :=
  bytes.flatMap fun y => (frames (y.1 / pageBytes)).map fun frame =>
    (frame * pageBytes + y.1 % pageBytes, y.2)

def actionReads : WorldAction → State → Bytes
  | .fileAccess file old _, x => inFrames (fun source => (x.pageCacheFrame file source).toList) old
  | _, _ => []

def State.view (x : State) (i : Nat) (asked : U64) (signo : Signo) : TaskView :=
  let queue := fun shared => blockable (asked &&& sigset ((x.pending.filter fun g =>
    isFor (x.task i).tid g && g.processDirected == shared).map (·.signo)))
  ⟨(x.task i).blocked, asked, queue false, queue true,
    ((x.nextSignal i (blockable (sigset [signo]))).filter (·.signo == signo)).map siginfoBytes⟩

/-- In a dying process only the mask counts. -/
def State.shows (x : State) (i : Nat) (signo : Signo) (found : TaskView) : Bool :=
  x.tasks.any (·.thread == i) && found.blocked == (x.task i).blocked
    && (x.dying || found == x.view i found.asked signo)

/-- Linux may have the page mapped with these rights, or free. -/
def MmState.mayHave (x : MmState) (prot : Option U64) (page : Nat) : Bool :=
  match x.pages.get page, prot with
  | none, none => true
  | none, some _ => !x.surelyUnmapped page && !x.mustFault .read (inBytes page)
  | some _, none => false
  | some m, some given =>
    let found := (mappingOf given 0 .normal).rights
    if x.rightsExact.get page then m.rights == found else hasFlags m.rights 0#64 found

/-- Linux may have one such mapping at `p`, or a gap. A stack that is `whole` is one mapping. -/
def MmState.mayShow (x : MmState) (p : PageRange) (prot : Option U64) : Bool :=
  let s := x.stack
  p.toList.all (x.mayHave prot)
    && (prot.isNone || !s.whole || p.disjoint s.pages || (p.first == s.low && p.stop == s.top))

def actionFinds : WorldAction → State → Bool
  | .dropWakes id calm, x =>
    (x.focus x.spaces (·.pid == id)).all fun y => calm != y.tasks.any (y.signalPending ·.thread)
  | .take i found signo, x =>
    found.all ((switchTo i x).shows i signo) && (signo == 0 || (switchTo i x).mayTake i)
