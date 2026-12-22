























































            (changes.set target ((changes.get target).finish 1)) waits
          (.watches list changes (waits.finish 1))
          .watches (prune waits (entries ++ kept.filter (·.number != target)))
          body := blur g.body
          flags := if flagsHeld then g.flags else f.flags.filter fun _ => !use.setsFlags
          flagSets := f.flagSets.finish use.setsFlags.toNat
          moves := f.moves.finish use.moves.toNat }
        (changes.set target ((changes.get target).begin 1)) waits
        (settle i r calm (kept.filter (·.number == target))).map fun entries =>
        admitIf (!apart || ·.all fun y => list.any (reports r.before y)) ((part 0).zip (part 4))
        admitIf (got == 1 && · != some 0) value (.count (value.map (· - 1)) true)
        else some { g with
        if r.number 2 == SEEK_SET then some 0 else position.filter fun _ => r.number 2 == SEEK_CUR
        if use.releases && !f.copied && !r.failed then none
        let calm := (before.get target).calmUntil (changes.get target) 1
        let kept := list.filter (·.file.all r.before.holdsFile)
        let part := fun skip => Answered.pieces 12 ((r.output 1).drop skip) r.count
        turn := turn, file := name.filter r.before.holdsFile, adder := none, gone := r.failed }
        || first.all fun u => shown.any (FdTable.displaced i · u t)
      !(listed && r.result == negErrno ENOENT) && !(unlisted && r.result == negErrno EEXIST)
      else admitIf (got != 0 && ·.all (· == got)) value (.count (some 0) false)
      else admitIf (·.all (· <ᵇ 2 ^ 64 - 1)) sum (.count sum semaphore)
      else admitIf (·.all (· == shown)) f.flags { f with flags := some shown } }
      else if r.failed then some (if r.result == negErrno EFAULT then f.body.blur else f.body)
      else if r.failed then some f.body
      else if semaphore then
      flagSets := f.flagSets.begin use.setsFlags.toNat, moves := f.moves.begin use.moves.toNat }
      if isWait r then admitIf (waitsRightly n r f && ·.all (2 ^ 64 - 1 ≤ᵇ ·)) sum f.body
      if isWait r then admitIf (waitsRightly n r f && ·.all (· == 0)) value f.body
      if r.failed then some f
      if r.failed then some f.body else admitIf (·.all lands) start (.offset (some r.count))
      let got := (u64At (r.output 1) 0).toNat
      let lands := fun k => (k + r.number 1) % 2 ^ 64 == r.count
      let shown := r.count &&& SETFL_MASK
      let start :=
      let sum := (value.filter fun _ => fixed).map (· + (u64At ((r.input 1).take 8) 0).toNat)
      made := o.made + 1 }
      match f.body with
      match old, f.body with
      names := o.names.set y.1 (some o.made), files := o.files.set o.made (some f)
      o.change name fun _ =>
      shared := f.shared || t.slots.get use.number == .unknown
      { w with
      | .watches _ before _, .watches list changes waits =>
      | .watches list changes waits =>
      | .watches list changes waits => .watches (if event.isEmpty then list else new :: list)
      | .watches list changes waits => .watches (prune waits list) changes (waits.begin 1)
      | _, other => some other
      | other => other)
      | other => other)
      | other => some other
      || y.fds.all fun t => all.any ((t.finish i).contested ·.number)
     if ours then atStart (arg 2) fun f => f else lends (arg 2)]
    ((use.ends r e.body sure).or (admitIf r.before.refuses r.result sure)).map fun g =>
    (ends : Answered → FileBody → OpenFile → Option FileBody) : FileUse :=
    (fun
    (fun
    (old &&& (SETFL_MASK - O_NONBLOCK)) + if blocks then 0 else O_NONBLOCK)
    (old.stopAll r all placed).map ({ y with openFiles := · }))
    (view : State → SyscallReply → Answered) (c : M SyscallReply) : M SyscallReply := do
    .offset ((position.filter fun _ => !appends).map (· + r.count))
    [controls (arg 0) i (arg 2) (asked.input 3),
    else !if r.number 1 == EPOLL_CTL_ADD then listed else unlisted
    else [onFlags (arg 0) fun _ => some (arg 2 &&& SETFL_MASK)]
    else if arg 1 != F_SETFL then []
    else if r.failed then w
    else { w with turn := none, gone := w.gone || (listed && w.turn == turn) }
    ends r _ f :=
    ends r _ f := some { f with flags := if r.failed then f.flags else new f.flags } }
    ends r old f := (ends r old f).map ({ f with body := · }) }
    fun r _ f =>
    fun r old f =>
    if after w != w && rest.contains (after w) then rest else after w :: rest
    if arg 1 == F_GETFL then [getsFlags (arg 0)]
    if r.failed then
    if w.adder == some i then
    let appends := writes && f.flags.all (· &&& O_APPEND != 0)
    let begun := fun t => all.foldr (OpenFiles.start i t) x.openFiles
    let blur := fun (b : FileBody) => if calm then b else b.blur
    let calm := !use.moves || e.moves.calmUntil f.moves 1
    let flagsHeld := e.flagSets.calmUntil f.flagSets use.setsFlags.toNat
    let late := all.any fun use => { x with fds := first }.turn use.number != x.turn use.number
    let others := { y.openFiles with users := y.openFiles.users.filter (·.1 != i) }
    let ours := (asked.before.openFiles.names.get (arg 0)).any asked.before.holdsFile
    let placed := (shown.zipIdx.foldr (OpenFiles.put old p) others).loseIf raced
    let r := view ({ y with openFiles := placed }.since i first) a
    let raced := (p.shown a).isNone || shown.any others.inUse
    let shown := (p.shown a).getD []
    let sure := { f with flags := f.flags.filter fun _ => flagsHeld, body := blur f.body }
    match f.body with
    match f.body with
    match f.body with
    OpenFiles :=
    r.result != negErrno (if flags &&& O_NONBLOCK == 0 then EAGAIN else ERESTARTSYS)
    setsFlags := true
    some { OpenFile.new none .stream with copied := true }
    use.starts { f with
    users := (i, use.number) :: o.users }
    { o with
    { x with openFiles := ((x.fds.map begun).getD x.openFiles).loseIf late }
    | .count value semaphore =>
    | .count value semaphore =>
    | .offset position =>
    | _ => admitIf (waitsRightly n r) f (advanced false r f)
    | _ => admitIf (waitsRightly n r) f (advanced true r f)
    | other => some other
    ⟨target, none, none, (u64At event 0).field 0 32, (u64At event 4).toNat, some i, false⟩
  (atRequest aim c).interpret (onReply fun a y =>
  (r.before.fdInfo n).kind.all [.named, .socket, .memfd].contains || f.flags.all fun flags =>
  (setsFlags moves releases : Bool)
  (x.fds.map (·.files.gives.get n)).filter fun _ => x.fdState n == .live
  atStart n fun f => { f with copied := true, shared := f.shared || f.body.isList }
  ends : Answered → FileBody → OpenFile → Option OpenFile
  fresh : (place : Nat) → Option OpenFile
  fun
  if fits || r.before.refuses r.result then some (entries.foldr once []) else none
  let after := fun (w : Watch) =>
  let aim := fun (y : State) => if p.target.any y.openFiles.inUse then loseFiles y else y
  let all := p.source.toList.map FileUse.copies ++ uses
  let allowed := w.events ||| EPOLLERR ||| EPOLLHUP
  let arg := asked.number
  let count := fun (f : OpenFile) =>
  let fits :=
  let listed := turn.isSome && others.any fun w => !w.gone && w.turn == turn
  let listGoes := (name.bind o.files.get).any fun f => f.body.isList && (count f).shared
  let name := o.names.get use.number
  let name := old.names.get use.number
  let name := turn.bind fun _ => r.before.openFiles.names.get (r.number 2)
  let new : Watch :=
  let old := x.openFiles
  let once := fun w (rest : List Watch) =>
  let others := entries.filter (·.adder != some i)
  let turn := (r.before.turn (r.number 2)).filter fun _ => calm
  let unlisted := calm && others.all (·.gone)
  let x ← getModifyState fun x =>
  list.filter (!·.gone || waits.begun != waits.done)
  match (p.fresh y.2).filter fun _ => old.losses == o.losses with
  match f.body with
  match name.bind old.files.get, (name.bind o.files.get).filter (!·.shared) with
  moving n fun r f =>
  moving n fun r f =>
  moving n fun r f =>
  moving n fun r f => admitIf (waitsRightly n r) f (advanced writes r f)
  number : Nat
  onBody n
  onBody n
  onFlags n (·.map fun old =>
  shown : SyscallReply → Option (List Nat)
  source : Option Nat
  starts : OpenFile → OpenFile
  target : Option Nat
  w.data == event.2.toNat && event.1.field 0 32 ||| allowed == allowed && w.file.all x.holdsFile
  { atStart n fun f => f with
  { atStart n fun f => f with
  { atStart n fun f => { f with body := starts f.body } with
  { loseIf (t.contested use.number || listGoes) (change name (·.map count) o) with
  { o with files := name.toList.foldr (fun k t => t.set k (f (t.get k))) o.files }
  { onBody n (fun b => b) fun r _ => ends r with moves := true }
  | .close => if asked.before.tasks.length == 1 then [closes (arg 0)] else []
  | .count _ semaphore => .count none semaphore
  | .epoll => .watches [] (.const .none) .none
  | .epoll_ctl =>
  | .epoll_wait | .epoll_pwait | .epoll_pwait2 => [awaits (arg 0) apart]
  | .eventfd => .count (some first) (asked &&& EFD_SEMAPHORE != 0)
  | .fcntl =>
  | .fsconfig => [shares (arg 4)]
  | .ifFlag arg _ => (word arg).toNat
  | .ioctl => if arg 1 == FIONBIO then [setsBlocking (arg 0) (asked.int 2 0 == 0)] else []
  | .lseek => [seeks (arg 0)]
  | .made kind _ => some (.new (some (asked &&& O_NONBLOCK)) (kind.body (word 0).toNat asked))
  | .memfd => .offset (some 0)
  | .mq_getsetattr => [shares (arg 0)]
  | .offset _ => .offset none
  | .offset position =>
  | .opened _ | .made .named _ | .made .pidfd _ =>
  | .other | .copy | .taken => none
  | .pipeEnds => some (.new (some (asked &&& (O_NONBLOCK + place * O_DIRECT))) .stream)
  | .preadv2 | .pwritev2 => [blurs (arg 0)]
  | .read => [reads (arg 0)]
  | .readv => [transfers (arg 0) false]
  | .sendfile => [blurs (arg 0), blurs (arg 1)]
  | .sendmsg | .sendmmsg => (fdsInControl (asked.input 6) (asked.input 6).length).map shares
  | .splice | .copy_file_range => [blurs (arg 0), blurs (arg 2)]
  | .watches _ _ _ => true
  | .write => [writes (arg 0) fixed]
  | .writev => [transfers (arg 0) true]
  | [], o => some o
  | _ => .stream
  | _ => 0
  | _ => []
  | _ => false
  | _, _ => some o
  | none => { o with names := o.names.set y.1 (p.source.bind old.names.get) }
  | other => other
  | other => other.blur
  | some e, some f =>
  | some f =>
  | use :: rest, o => (stop old r use o).bind (stopAll old r rest)
  ⟨flags, body, .none, .none, false, false⟩
-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-! ## Around a call -/
/-! ## Flags -/
/-! ## Lists of `epoll` -/
/-! ## New files -/
/-! ## Offsets and counts -/
/-! Flags, offsets, counts and `epoll` lists of files that only the process holds. A part is
/-- `asked` has no reply. No one else can change the data at argument 1 if it is `fixed`, nor the
/-- `asked` has the flags of the call. -/
/-- `y` is the number and its place in the reply. A new file counts if nothing was lost
/-- All is lost if another file may be at the number, or a list is shared. -/
/-- Entries that are gone stay while a wait is under way. -/
/-- How often the live number has been given. -/
/-- It runs in `FdUse.around`, so the table does not show the reply yet. Linux may look numbers up
/-- Other than for files and sockets, only nonblocking calls give EAGAIN, and only blocking
/-- Others get hold of the file. -/
/-- The call began in `old`. -/
/-- The call puts files at the numbers `shown`: new ones, or that of `source`. If `shown` is `none`
/-- The entries for the number that thread `i` names, which no other call changed if `calm`. The
/-- The event has the data of the entry, and only what it asked for, errors and hang-ups. -/
/-- The file gets a second number. -/
/-- The offset or count is no longer known. -/
/-- What a call does to the file at a number. `ends` gets the reply, the body before the call and
/-- Whoever polls a list holds its files meanwhile. -/
@[expose] public section
before this step (`late`), at the request (`aim`) or by the reply (`raced`). -/
checked or learnt only if no other call changed it meanwhile. -/
def advanced (writes : Bool) (r : Answered) (f : OpenFile) : FileBody :=
def atStart (f : OpenFile → OpenFile) : FileUse := ⟨n, false, false, false, f, fun _ _ => some⟩
def awaits (apart : Bool) : FileUse :=
def blurs : FileUse := moving n fun _ f => some f.body.blur
def change (name : Option Nat) (f : Option OpenFile → Option OpenFile) (o : OpenFiles) :
def closes : FileUse := { atStart n fun f => f with releases := true }
def controls (i target : Nat) (event : List Byte) : FileUse :=
def copies : FileUse := atStart n ({ · with copied := true })
def FileBody.blur : FileBody → FileBody
def FileBody.isList : FileBody → Bool
def FileKind.body (first asked : Nat) : FileKind → FileBody
def fileUses (i : Nat) (asked : Answered) (fixed apart : Bool) : Sysno → List FileUse :=
def followingFiles (i : Nat) (first : Option FdTable) (uses : List FileUse) (p : Placing)
def getsFlags : FileUse :=
def inUse (o : OpenFiles) (n : Nat) : Bool := o.users.any (·.2 == n)
def isWait (r : Answered) : Bool := [negErrno EAGAIN, negErrno ERESTARTSYS].contains r.result
def lends : FileUse :=
def loseIf (raced : Bool) (o : OpenFiles) : OpenFiles := if raced then o.lose else o
def Mark.flags (word : Nat → U64) : Mark → Nat
def moving (ends : Answered → OpenFile → Option FileBody) : FileUse :=
def NewFile.fresh (word : Nat → U64) (asked place : Nat) : NewFile → Option OpenFile
def onBody (starts : FileBody → FileBody)
def onFlags (new : Option Nat → Option Nat) : FileUse :=
def OpenFile.new (flags : Option Nat) (body : FileBody) : OpenFile :=
def Placing.nothing : Placing := ⟨none, none, fun _ => none, fun _ => some []⟩
def prune (waits : CallCount) (list : List Watch) : List Watch :=
def put (old : OpenFiles) (p : Placing) (y : Nat × Nat) (o : OpenFiles) : OpenFiles :=
def reads : FileUse :=
def reports (x : State) (event : U64 × U64) (w : Watch) : Bool :=
def seeks : FileUse :=
def setsBlocking (blocks : Bool) : FileUse :=
def settle (i : Nat) (r : Answered) (calm : Bool) (entries : List Watch) : Option (List Watch) :=
def shares : FileUse := atStart n ({ · with shared := true })
def start (i : Nat) (t : FdTable) (use : FileUse) (o : OpenFiles) : OpenFiles :=
def State.holdsFile (x : State) (name : Nat) : Bool := (x.openFiles.files.get name).isSome
def State.turn (x : State) (n : Nat) : Option Nat :=
def stop (old : OpenFiles) (r : Answered) (use : FileUse) (o : OpenFiles) : Option OpenFiles :=
def stopAll (old : OpenFiles) (r : Answered) : List FileUse → OpenFiles → Option OpenFiles
def transfers (writes : Bool) : FileUse :=
def waitsRightly (r : Answered) (f : OpenFile) : Bool :=
def writes (fixed : Bool) : FileUse :=
dropped. -/
end FileUse
end OpenFiles
end X86.User.Linux
file is surely `listed`, surely `unlisted`, or neither. A changed entry that equals a later one is
from `first` on. All is lost if a number that the call looks up or fills changes hands meanwhile:
it may be any file at any number. `target` is a number that the call replaces. -/
meanwhile. -/
module
namespace FileUse
namespace OpenFiles
namespace X86.User.Linux
ones are interrupted. -/
open FileUse in
output there if it is `apart`. -/
public import X86User.Linux.External.FdPromises
structure FileUse where
structure Placing where
variable (n : Nat)
what is sure of the file now. It gives the file after the call, or refuses the reply. -/
