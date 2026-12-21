-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import X86User.Proofs.Interp
import X86Run.Run.Names
import X86Run.Run.Engine.NewProcess
import X86Run.Run.Engine.Pick
import X86Run.Run.Host.Processor
import X86Run.Run.Host.Program
import X86Run.Run.Engine.Vdso

/-! Loads a program and runs it, with this machine as the outside world. -/
namespace X86.User.Runner
open Linux

structure Options where
  box : String := ""
  seed : Nat := 1
  stack : Nat := 2 ^ 23
  threads : Nat := 64
  cpus : Nat := 4
  allocator : Allocator := .any
  (net chip amx count : Bool := false)
  command : List String := []

/-- Reads up to the first word that is not an option. -/
def Options.parse (o : Options) : List String → Option Options
  | "--box" :: box :: rest => parse { o with box } rest
  | "--seed" :: seed :: rest => do parse { o with seed := ← seed.toNat? } rest
  | "--stack" :: n :: rest => do parse { o with stack := (← n.toNat?) <<< 20 } rest
  | "--threads" :: n :: rest => do parse { o with threads := ← upTo PID_MAX_LIMIT n } rest
  | "--cpus" :: n :: rest => do parse { o with cpus := ← upTo 8192 n } rest
  | "--net" :: rest => parse { o with net := true } rest
  | "--chip" :: rest => parse { o with chip := true } rest
  | "--amx" :: rest => parse { o with amx := true } rest
  | "--count" :: rest => parse { o with count := true } rest
  | command => some { o with command }

def describe : Exception → String
  | .pageFault la { kind := .execute, .. } _ => s!"a jump or vDSO call to address {hex la.toNat}"
  | .pageFault _ { privilege := .implicit, .. } _ => "a read of a segment descriptor or gate"
  | .pageFault la .. => s!"a bad access to address {hex la.toNat}"
  | .divideError => "a division error"
  | .invalidOpcode => "an invalid instruction"
  | .generalProtection _ | .stackFault _ => "a protection fault"
  | .x87Error | .simdError => "a floating-point exception"
  | e => s!"the processor exception with vector {e.vector.toNat}"

/-- `last` is how the thread left user mode. -/
def explain (last : Thread interface κ) : StopReason → String
  | .stuck gap => gap.words
  | .privileged => "an instruction that uses state outside the process"
  | .badBuffer x =>
    s!"a system call whose {x.size}-byte buffer at {hex x.start.toNat} isn't all mapped as needed"
  | .other what => what
  | .undefined =>
    match last with
    | .running _ _ (.exit (.raise e)) => describe e
    | .running r _ _ =>
      let args := (syscallArgs r.user).map (hex ·.toNat)
      let number := callNumber r.user
      let call := (Sysno.decode number).elim s!"number {number}" (·.name)
      s!"system call {call} with arguments {" ".intercalate args}"
    | _ => "the delivery of a signal"

def place : Thread interface κ → Thread interface κ → String
  | .running r _ _, _ | _, .running r _ _ => s!" (instruction at {hex r.rip.toNat})"
  | _, _ => ""

def unknown (call : Sysno) : IO α := die s!"system call {call.name} cannot be passed to the host"

/-- A request under way. -/
structure Waiting where
  thread : Nat
  request : Request
  call : Outside.Pending

variable (launch : Launch) (sealed : IO.Ref (List Nat)) (makers : IO.Ref (List (U64 × U64)))
  (lines : IO.Ref (Array (Option Nat))) (image : List PageRange) {setup : Setup State}
  {Start : UserMachine interface State → Prop}

/-- `lines` has the thread of each line. A new thread takes the first line that is free. -/
def lineOf (s : RunState State) (i : Nat) : IO Outside.Line := do
  let owners ← lines.get
  let some k := owners.idxOf? i <|> owners.findIdx? (·.all (s.threads.get · |>.isAbsent))
    | die s!"more than {owners.size} threads"
  unless owners[k]! == i do lines.set (owners.set! k i)
  return k.toUInt64

/-- The segments of a program that has just been loaded, and of its dynamic linker. -/
def imageOf (x : State) (file linker : File) : List PageRange :=
  let told := fun key => ((x.savedAuxv.lookup key).getD 0).toNat
  let pages := fun (parsed : Option Elf) (base : Elf → Nat) => parsed.toList.flatMap fun e =>
    e.segments.map fun g => PageRange.between (base e + g.pageStart) (base e + g.pageEnd)
  pages (Elf.parse file) (told AT_ENTRY - ·.entry)
    ++ pages (Elf.parseInterpreter linker) fun _ => told AT_BASE

/-- The mapped pages below the stack, in order. -/
def pagesBelowStack (x : State) : List Nat :=
  let mapped := (x.allocHistory.filter (·.1 matches .map ..)).filterMap (·.2)
  let ranges := (x.vdso :: image ++ mapped).mergeSort (·.first ≤ ·.first)
  let add := fun ((seen, found) : Nat × List (List Nat)) (p : PageRange) =>
    let first := max seen p.first
    let stop := min x.stack.low (p.first + p.count)
    (max first stop, (List.range' first (stop - first)).filter (x.pages.get · |>.isSome) :: found)
  (ranges.foldl add (0, [])).2.reverse.flatten

/-- The guest's `/proc/self/maps` has addresses and rights, and names only the main stack. -/
def procSelfMaps (x : State) : Request → Request
  | q@(.syscall .openat [_, .input path, flags, _] _)
  | q@(.syscall .open_ [.input path, flags, _] _) =>
    if path != bytesOf "/proc/self/maps".toUTF8 then q else
    let address := fun page => (hex (page * pageBytes)).drop 2
    let low := address x.stack.low
    let rights := fun page => String.ofList <| (x.pages.get page).toList.flatMap fun m =>
      [if m.readable then 'r' else '-', if m.writable then 'w' else '-',
       if m.executable then 'x' else '-', if x.shared.get m.frame then 's' else 'p']
    let runs := (pagesBelowStack image x).splitBy fun a b => a + 1 == b && rights a == rights b
    let line := fun (run : List Nat) =>
      s!"{address run.head!}-{address (run.head! + run.length)} {rights run.head!} 0 0:0 0\n"
    let stack := s!"{low}-{address x.stack.top} rw-p 0 0:0 0 [stack]\n"
    Outside.openText (bytesOf (String.join (runs.map line) ++ stack).toUTF8) flags
  | q => q

variable (setup) in
/-- The next program has been told its descriptors, so the threads that it ends close none. -/
def send (s : RunState State) (i : Nat) (q : Request) (forced : Option U64) :
    IO Outside.Pending := do
  let line ← lineOf lines s i
  if let .execve path args env more _ := q then
    let auxv := launch.auxv.flatMap fun y => y.1.toBytes ++ y.2.toBytes
    let stack := s.kernel.stack.limit.toNat
    let closing := fun n => (switchTo i s.kernel).fds.any (·.mayBeClosed n)
    return ← answerExecve line auxv (pathToOpen path more) args env stack closing forced
  let alone := (switchTo i s.kernel).tasks.length == 1
  let plain := fun flags => hasFlags flags 0 (CLONE_FS ||| CLONE_FILES ||| CLONE_SYSVSEM)
  let y := switchTo i s.kernel
  let promised := fun result => match q with
    | .syscall call args _ =>
      let words := args.map fun | .value v => v | _ => 1
      (Signature.find call (words ++ [0])).all fun c =>
        (c.fdPromises (y.since i y.fds) words (args.map (·.contents)) fun _ => false).all (· result)
    | _ => true
  let forced := forced.filter promised <|> match q with
    | .syscall .unshare [.value v] _ => some (if alone && plain v then 0 else negErrno EPERM)
    | .syscall .close .. => guardThen (switchTo i s.kernel).inExec (negErrno EBADF)
    | .syscall .close_range .. => guardThen (switchTo i s.kernel).inExec 0
    | .syscall .seccomp [_, .value v, _, _] _ =>
      let x := switchTo i s.kernel
      let apart := x.tasks.reverse.find? (!·.filterAdders.isPrefixOf (x.task i).filterAdders)
      (apart.filter fun _ => v.toNat &&& SECCOMP_FILTER_FLAG_TSYNC != 0).map fun t =>
        if v.toNat &&& SECCOMP_FILTER_FLAG_TSYNC_ESRCH != 0 then negErrno ESRCH else t.tid
    | .syscall .clone [_, _, _] _ => some (negErrno EPERM)
    | .syscall .clone (.value v :: _) _ =>
      guardThen (has v CLONE_VM && s.full setup) (negErrno EAGAIN)
    | _ => none
  let rooms := (s.threads.get i).pinned.filter (·.buffer.kind == .write)
  let old _ := rooms.map (·.loc.map (s.mem.view (.processor i)).get)
  let some call ← Outside.submit line (procSelfMaps image s.kernel q) (forced := forced)
    (old := old) | unknown q.call
  return call

def livePending (x : State) : List SigInfo := x.pending.filterMap x.checked

/-- A signal for the current process. A timer adds the count of the signal that is pending. -/
def signalOf (x : State) (info : List Byte) : SigInfo :=
  let target := u64At info 120
  let g : SigInfo := ⟨if target == 0 then x.pid else target,
    target == 0 || !x.isRoot, (u64At info 0).field 0 32, (u64At info 8).slice 0 32,
    .ofBytes 256 (info.drop 16), none⟩
  let same := fun old => (timerOf g).isSome && timerOf old == timerOf g
  match (livePending x).find? same with
  | none => g
  | some old =>
    let count := min (g.fields.field 32 32 + old.fields.field 32 32 + 1) (2 ^ 31 - 1)
    { g with fields := g.fields.splice 32 (Bits.ofNat 32 count) }

/-- SIGCHLD from Linux, which has a positive code, names the thread that made the child or, once
that has ended, the oldest. `made` lists children with that thread, the newest first. -/
def toMaker (made : List (U64 × U64)) (x : State) (g : SigInfo) : SigInfo :=
  let maker := (made.lookup ((g.fields.slice 0 32).zext 64)).filter x.hasTid
    <|> x.tasks.getLast?.map (·.tid)
  if g.signo == SIGCHLD && g.code.any (Bits.slt 0#32) then { g with target := maker.getD g.target }
  else g

/-- The world finds or leaves bytes in files, or resizes them. -/
def access (x : Reached setup Start) (data : ByteArray) (finds : Bool) : Reached setup Start :=
  (unbundle data).foldl (init := x) fun x part =>
    let (file, number) := (.ofNat 64 (unpackWord part 0), unpackWord part 8)
    let bytes := (List.range' number part.size).zip ((bytesOf part).drop 16)
    let a := if finds then .fileAccess file bytes [] else .fileAccess file [] bytes
    x.applyAction (if bytes.isEmpty then .truncate file number else a) false

/-- Tells the host of stores to shared mappings, a new mapping or thread, a child of `vfork` and the
action for SIGCHLD. A mapping joins `sealed` if it can never be writable. Numbers of frames double
at each `fork`, so the host gets them modulo a prime. -/
def writeBack (x : Reached setup Start) : IO (Reached setup Start) := do
  let base := x.state.kernel
  let mut found := .empty
  for v in if base.writesFiles then base.pageCache else [] do
    for frame in [v.frame:v.frame + v.pages.count], source in [v.offset:2 ^ 52] do
      let page := x.state.ram.page frame
      let renewed ← Outside.mayBeDirty (frame % (2 ^ 61 - 1)).toUInt64 page
      if renewed && base.pageCacheFrame v.file source == frame then
        unless page.isEmpty do found := found ++ (← Outside.writeBack v.file source page)
  let line := lineOf lines x.state
  match x.state.lastEvent.filter needsHost with
  | some (.notice i (.mapped place)) =>
    let number := place.map (·.1)
    if ← Outside.mapped (← line i) number then sealed.modify (number.toList ++ ·)
  | some (.notice i (.growing number a size gained)) =>
    for v in base.files.find? (·.number == number) do
      let offset := v.filePage ((a + size).toNat / pageBytes) * pageBytes
      Outside.growing (← line i) number (packWords [offset, gained.toNat])
  | some (.notice i (.sigaction _ action)) => Outside.setSigchldAction (← line i) action
  | some (.notice i (.started j _)) => Outside.copyName (← line i) (← line j)
  | some (.notice _ (.forked _ (some j) _)) => Outside.attachVforkChild (← line j)
  | _ => pure ()
  return access x found (finds := true)

/-- Passes on changes to files, and signals except those that would stop the process. Number zero
says that a timer has changed. -/
partial def listen (x : Reached setup Start) : IO (Reached setup Start) := do
  let changes ← Outside.changes
  unless changes.isEmpty do return ← listen (access x changes (finds := false))
  let data := bytesOf (← Outside.newSignals)
  let made ← makers.get
  return (List.range (data.length / 128)).foldl (init := x) fun x k =>
    let (all, info) := (x.state.kernel, data.drop (128 * k))
    (all.focus all.spaces (·.pid == u64At info 120) <|> rootOf all).elim x fun y =>
    let g := toMaker made y (signalOf y info)
    if g.signo == 0 then x.applyAction (.setTimer y.pid (g.fields.slice 0 32) .stale) false
    else if y.disposition g.signo == .stop then x
    else
      let count := g.fields.slice 32 32
      let act := (timerOf g).elim (.signal y.pid g) (.expire y.pid · (.repeats count) g)
      x.applyAction act (fatalSignalPending (postExternal g false y))

/-- A child of `vfork` ends as in the model, though SIGKILL may reach its stand-in first. -/
def asEnded (x : State) (q : Request) (a : SyscallReply) : SyscallReply := Id.run do
  let some (.found id (some (.killed ..))) := (WaitCall.ofRequest q).bind (·.outcome false a) | a
  let shown : ExitStatus → Option (Bits 32 × Nat × Nat)
    | .exited code => some (CLD_EXITED, code.toNat, 256 * code.toNat)
    | .killed signo => some (CLD_KILLED, signo, signo)
    | .replaced _ => none
  let child := x.family.children.find? (·.pid == id)
  let some (code, value, word) := child.bind (·.status) >>= shown | a
  let int := fun n => (Bits.ofNat 32 n).toBytes
  let info := fun (old : List Byte) => old.take 8 ++ code.toBytes ++ old.extract 12 24 ++ int value
