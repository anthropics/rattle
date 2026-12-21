


































        (c.fdPromises (y.since i y.fds) words (args.map (·.contents)) fun _ => false).all (· result)
        die "a child of vfork waits after the program of its parent has ended"
        die "every thread is waiting for another"
        if v.toNat &&& SECCOMP_FILTER_FLAG_TSYNC_ESRCH != 0 then negErrno ESRCH else t.tid
        return (x, w :: still)
        unless page.isEmpty do found := found ++ (← Outside.writeBack v.file source page)
        ⟨negErrno ERESTARTNOHAND, a.outputs.map fun _ => [], none⟩
       if m.executable then 'x' else '-', if x.shared.get m.frame then 's' else 'p']
      (.loaded loaded) (imageOf l.kernel (fileOf file) launch.interpreter) options.count false
      (apart.filter fun _ => v.toNat &&& SECCOMP_FILTER_FLAG_TSYNC != 0).map fun t =>
      (Signature.find call (words ++ [0])).all fun c =>
      (the runner drops the rights of root)"
      [if m.readable then 'r' else '-', if m.writable then 'w' else '-',
      a virtual machine must pass the host's processor through"
      blocked := (← Outside.inherited false).toBitVec
      die "the host gave a reply that the kernel specification does not allow"
      die s!"the box {box} contains x86-run; choose another folder"
      else [EBADF].filter fun _ => isErrno reply.result
      else asEnded x.state.kernel w.request a
      fixedLayout := ← Outside.fixedLayout 0, descriptors, lowestFds := true, fdLimit := none
      guardThen (has v CLONE_VM && s.full setup) (negErrno EAGAIN)
      if (switchTo w.thread x.state.kernel).inExec then return x
      if last.isSome && !waiting.any sleeps then
      if let some y := replies.findSome? (x.receive w.thread w.request) then return y
      if polls && cut && a.result == 0 then
      if renewed && base.pageCacheFrame v.file source == frame then
      if waiting.isEmpty then IO.sleep 1
      ignored := (← Outside.inherited true).toBitVec
      kernel := quickKernel options.allocator .alone, ownSignals, inUse := State.pidKnown
      let (x, still) ← handOut x 0 hear rest
      let (x, waiting) ← handOut x 200 (listen makers) waiting
      let act := (timerOf g).elim (.signal y.pid g) (.expire y.pid · (.repeats count) g)
      let apart := x.tasks.reverse.find? (!·.filterAdders.isPrefixOf (x.task i).filterAdders)
      let args := (syscallArgs r.user).map (hex ·.toNat)
      let call := (Sysno.decode number).elim s!"number {number}" (·.name)
      let count := g.fields.slice 32 32
      let number := callNumber r.user
      let offset := v.filePage ((a + size).toNat / pageBytes) * pageBytes
      let page := x.state.ram.page frame
      let renewed ← Outside.mayBeDirty (frame % (2 ^ 61 - 1)).toUInt64 page
      let sleeps w := timing w.thread || [.nanosleep, .clock_nanosleep].contains w.request.call
      let words := args.map fun | .value v => v | _ => 1
      let x := switchTo i s.kernel
      loop x waiting exposed seed last
      maxThreads := options.threads
      Outside.growing (← line i) number (packWords [offset, gained.toNat])
      Outside.interrupt w.call.line
      Outside.timerSignalTaken (g.fields.field 0 32).toUInt32 (g.fields.field 32 32).toUInt32
      pick := pick ((launch.auxv.lookup AT_UID).getD 0) }
      refusals := Outside.refusals, keepsIds := true }
      return (← give x, still)
      return ← handOut (x.release w.thread) 0 hear rest
      s!"system call {call} with arguments {" ".intercalate args}"
      s!"{address run.head!}-{address (run.head! + run.length)} {rights run.head!} 0 0:0 0\n"
      seccomp := refusedCalls, interpreter := fileOf linker
      stackLimit := .ofNat 64 options.stack, auxv := ← auxiliary cpu
      userMode | none | some false | some true => host.threadMode 0 _
      w.request matches .execve .. && t matches .inKernel _ (.ask (.getModify _) _)
      wish d := (profile d).pick (d matches .free _)
      x.applyAction act (fatalSignalPending (postExternal g false y))
      | die "the program given to execve cannot be loaded; see x86-user/docs/COVERAGE.md"
      | let (x, still) ← handOut x micros hear rest
    && ((List.range' 1 64).removeAll [32, 33]).all (x.disposition · != .handle)
    (248, "add_key"), (249, "request_key"), (250, "keyctl"),
    (298, "perf_event_open"), (300, "fanotify_init"),
    (321, "bpf"), (323, "userfaultfd"), (330, "pkey_alloc"),
    (425, "io_uring_setup"), (447, "memfd_secret")]
    (64, "semget"), (68, "msgget"), (206, "io_setup"), (240, "mq_open"),
    (all.focus all.spaces (·.pid == u64At info 120) <|> rootOf all).elim x fun y =>
    (AT_CLKTCK, 100), (AT_FLAGS, 0)] ++ [AT_UID, AT_EUID, AT_GID, AT_EGID].zip ids ++
    (counts exposed : Bool) : IO Unit := do
    (hear : Reached setup Start → IO (Reached setup Start)) :
    (last : Option (Reached setup Start × Nat)) (parent : Option Nat := none) :
    (max first stop, (List.range' first (stop - first)).filter (x.pages.get · |>.isSome) :: found)
    (old := old) | unknown q.call
    (x : Reached setup (Origin setup boot file launch)) (image : List PageRange)
    ++ pages (Elf.parseInterpreter linker) fun _ => told AT_BASE
    -- The host does not have the pages of the guest, and may refuse before it seeks a descriptor.
    .msync, .mincore, .mbind, .set_mempolicy_home_node]
    .ofBytes 256 (info.drop 16), none⟩
    <|> x.tasks.getLast?.map (·.tid)
    [(AT_SECURE, 0), (AT_HWCAP2, bases), (AT_RSEQ_FEATURE_SIZE, 33), (AT_RSEQ_ALIGN, 64)]
    die s!"the model does not cover {explain (x.last.get i) o}{place now (x.last.get i)}"
    e.segments.map fun g => PageRange.between (base e + g.pageStart) (base e + g.pageEnd)
    else
    else if y.disposition g.signo == .stop then x
    for a in reply.filter (!isErrno ·.result) do makers.modify ((a.result, (seen.task i).tid) :: ·)
    for frame in [v.frame:v.frame + v.pages.count], source in [v.offset:2 ^ 52] do
    for v in base.files.find? (·.number == number) do
    handOut ((← give x).release w.thread begins) 0 hear rest
    if (timerOf g).isSome && (rootPending x.state.kernel).all (timerOf · != timerOf g) then
    if box.components.isPrefixOf (← IO.appDir).components then
    if counts then say s!"{x.time} steps"
    if g.signo == 0 then x.applyAction (.setTimer y.pid (g.fields.slice 0 32) .stale) false
    if path != bytesOf "/proc/self/maps".toUTF8 then q else
    if timed && isErrno reply.result && x.state.runnable setup w.thread then
    if w.call.forced.isNone && w.call.canBeCut && (cut || over) then
    if w.request.call == .close_range then
    if ← Outside.mapped (← line i) number then sealed.modify (number.toList ++ ·)
    IO (Reached setup Start × Nat × Bool) := do
    IO Outside.Pending := do
    IO Unit := do
    IO.println usage *> (← IO.getStdout).flush *> Outside.finish 0 0
    let (all, info) := (x.state.kernel, data.drop (128 * k))
    let (file, number) := (.ofNat 64 (unpackWord part 0), unpackWord part 8)
    let (x, others) ← handOut x 0 pure others
    let a := if finds then .fileAccess file bytes [] else .fileAccess file [] bytes
    let address := fun page => (hex (page * pageBytes)).drop 2
    let auxv := launch.auxv.flatMap fun y => y.1.toBytes ++ y.2.toBytes
    let begins := fun t =>
    let bytes := (List.range' number part.size).zip ((bytesOf part).drop 16)
    let call := send launch lines image setup x.state i q (setup.fail q x.time seed)
    let closing := fun n => (switchTo i s.kernel).fds.any (·.mayBeClosed n)
    let count := min (g.fields.field 32 32 + old.fields.field 32 32 + 1) (2 ^ 31 - 1)
    let cut := w.request.cut
    let earlier := mine.find? (·.request.call == q.call)
    let errors := if w.request.call == .msync then [ENOMEM, EINVAL]
    let first := max seen p.first
    let g := toMaker made y (signalOf y info)
    let give := fun (x : Reached setup Start) => do
    let image := imageOf y.state.kernel (fileOfArray ⟨g.file⟩) (fileOfArray ⟨g.interpreter⟩)
    let line := fun (run : List Nat) =>
    let live ← w.call.wait micros
    let low := address x.stack.low
    let notice := fun (a : SyscallReply) =>
    let number := place.map (·.1)
    let over := timed && x.state.runnable setup w.thread
    let plain := host.systemRegs 0
    let polls := [.ppoll, .pselect6].contains w.request.call
    let replies := reply :: errors.map fun e => ⟨negErrno e, reply.outputs.map fun _ => [], none⟩
    let reply ← w.call.wait 0
    let rights := fun page => String.ofList <| (x.pages.get page).toList.flatMap fun m =>
    let runs := (pagesBelowStack image x).splitBy fun a b => a + 1 == b && rights a == rights b
    let some reply := live.map notice
    let some x := reply.bind (x.receive i w.request) | die "a bad reply to clone"
    let some y := x.child i | die "a child got the number of a thread"
    let some y := x.nextProgram i ends (.ofNat _ (randomNat (seed + 9) 2))
    let stack := s!"{low}-{address x.stack.top} rw-p 0 0:0 0 [stack]\n"
    let stack := s.kernel.stack.limit.toNat
    let stop := min x.stack.low (p.first + p.count)
    let tiled := { plain with xfd := host.xfdValue true }
    let timed := w.request matches .timeout ..
    let x ← hear x
    List Waiting → IO (Reached setup Start × List Waiting)
    match last with
    options.threads.toUInt64 options.cpus.toUInt64
    Outside.exec (← if copied then pure 0 else lineOf lines x.state i) g.descriptors
    Outside.finish code signal.toUInt8
    Outside.openText (bytesOf (String.join (runs.map line) ++ stack).toUTF8) flags
    Outside.releaseDescriptors
    return (x, i, true)
    return Waiting.mk i q (← earlier.elim call (pure ·.call))
    return ← answerExecve line auxv (pathToOpen path more) args env stack closing forced
    return ← loop x others true (nextSeed seed) last (guardThen (reply.any (!isErrno ·.result)) i)
    return ← runProcess options y image false true
    runProcess launch (← IO.mkRef []) (← IO.mkRef []) (setup := setup) options
    runProcess options y image counts true
    s!"a system call whose {x.size}-byte buffer at {hex x.start.toNat} isn't all mapped as needed"
    some (.errno EINVAL)
    target == 0 || !x.isRoot, (u64At info 0).field 0 32, (u64At info 8).slice 0 32,
    unless ← box.isDir do die s!"the box {box} is not a folder"
    vdsoOf (fileOf (← Outside.vdso))⟩
    x.applyAction (if bytes.isEmpty then .truncate file number else a) false
    { g with fields := g.fields.splice 32 (Bits.ofNat 32 count) }
    { host, valid := hostOf_valid ok, system x := cond (x.getD false) tiled plain
    { path := command.head!, args, env := ← ownStrings "environ"
    | .exited code => some (CLD_EXITED, code.toNat, 256 * code.toNat)
    | .killed signo => some (CLD_KILLED, signo, signo)
    | .replaced _ => none
    | .running _ _ (.exit (.raise e)) => describe e
    | .running r _ _ =>
    | .syscall .clone (.value v :: _) _ =>
    | .syscall .clone [_, _, _] _ => some (negErrno EPERM)
    | .syscall .close .. => guardThen (switchTo i s.kernel).inExec (negErrno EBADF)
    | .syscall .close_range .. => guardThen (switchTo i s.kernel).inExec 0
    | .syscall .seccomp [_, .value v, _, _] _ =>
    | .syscall .unshare [.value v] _ => some (if alone && plain v then 0 else negErrno EPERM)
    | .syscall call args _ =>
    | _ => "the delivery of a signal"
    | _ => none
    | _ => true
    | die "the model does not cover this processor (only Haswell, Gracemont, Zen and later); \
    | die s!"more than {owners.size} threads"
    | die s!"{program} or its interpreter is not a file that can be read and run \
    | if x.state.deadlocked setup && !exposed && unwakeable x.state.kernel then
    | unknown what
  (lines : IO.Ref (Array (Option Nat))) (image : List PageRange) {setup : Setup State}
  (net chip amx count : Bool := false)
  (ranges.foldl add (0, [])).2.reverse.flatten
  (unbundle data).foldl (init := x) fun x part =>
  -- Computed now, so that the turn can overwrite the state.
  -- Listening uses the last line, so a reply that waits there is taken first.
  allocator : Allocator := .any
  box : String := ""
  call : Outside.Pending
  command : List String := []
  cpus : Nat := 4
  else (calls.lookup number).map fun _ => .errno ENOSYS
  else g
  else if number == Sysno.seccomp.number && SECCOMP_GET_NOTIF_SIZES < argNat args 0 % 2 ^ 32 then
  for g in pending do
  for v in if base.writesFiles then base.pageCache else [] do
  if g.signo == SIGCHLD && g.code.any (Bits.slt 0#32) then { g with target := maker.getD g.target }
  if isForking (x.state.threads.get i) then
  if let (some _, some (y, j)) := (x.state.status, last) then return (y, j, false)
  if let .execve path args env more _ := q then
  if let .ok box ← (IO.FS.realPath options.box).toBaseIO then
  if let some o := x.state.stop setup i then
  if let some w := asked.find? (·.request.call == .clone) then
  if options.any (·.command == ["--help"]) then
  if shares then Outside.sharedMemoryTurn false
  if shares then Outside.sharedMemoryTurn true
  if vast || huge then some (.errno ENOMEM)
  if ← Outside.forkRunner (← if leaves then lineOf lines x.state i else Outside.newChild) then
  let (first, later) := asked.partition (·.call.line + 1 == (← Outside.newChild))
  let (mine, others) := waiting.partition (·.thread == i)
  let (x, i, copied) ← loop launch sealed makers lines image x [] exposed seed none
  let (x, still) ← handOut x 0 (listen makers) (first ++ others ++ later)
  let .isTrue ok := decEq (supported (cpuOf cpu)) true
  let .ok (file, linker, args) ← (resolveExecutable 0 command.head! command).run
  let .ok kept ← (Outside.descriptors 0).run | die "no descriptor is free"
  let add := fun ((seen, found) : Nat × List (List Nat)) (p : PageRange) =>
  let alone := (switchTo i s.kernel).tasks.length == 1
  let area := if hasTiles (cpuOf leaves) then whole else 512
  let asked ← sent.toList.mapM fun q =>
  let base := x.state.kernel
  let bases := if (cpuOf leaves).has .fsgsbase then 2 else 0
  let boot := Host.boot ⟨setup.host, Settings.usual (options.cpus - 1),
  let calls := [(29, "shmget"), (30, "shmat"), (31, "shmctl"), (67, "shmdt"),
  let changes ← Outside.changes
  let child := x.family.children.find? (·.pid == id)
  let command := given.drop (given.length - options.command.length)
  let counts := counts && !copied
  let counts t := isForking now && t matches .inKernel _ (.ask (.getModify _) _)
  let cpu ← processor options.amx
  let data := bytesOf (← Outside.newSignals)
  let data ← (← IO.FS.Handle.mk s!"/proc/self/{name}" .read).readBinToEnd
  let deadline := x.time + if parent.isSome then 2 ^ 20 else 1 + length
  let descriptors := numbersIn (bytesOf kept)
  let extras : LoaderChoices := ⟨.ofNat _ random, ← query .getpid⟩
  let finish := fun code (signal : Nat) => do
  let forced := forced.filter promised <|> match q with
  let g : SigInfo := ⟨if target == 0 then x.pid else target,
  let given ← ownStrings "cmdline"
  let held := x.state.kernel.files.map (·.number)
  let host := hostOf (cpuOf cpu)
  let huge := number == Sysno.mmap.number && has (args.getD 3 0) MAP_HUGETLB
  let ids ← [.getuid, .geteuid, .getgid, .getegid].mapM query
  let info := fun (old : List Byte) => old.take 8 ++ code.toBytes ++ old.extract 12 24 ++ int value
  let int := fun n => (Bits.ofNat 32 n).toBytes
  let last := if leaves && seen.isRoot then some (x, i) else last
  let launch : Launch :=
  let leaves := (x.state.ending setup i).isSome && !setup.lingers seen i now seed
  let length := uniform (if setup.fast then 20000 else 200) (seed + 1)
  let line := lineOf lines x.state
  let line ← lineOf lines s i
  let lines ← IO.mkRef ((Array.replicate setup.maxThreads none).set! 0 (some 0))
  let made ← makers.get
  let maker := (made.lookup ((g.fields.slice 0 32).zext 64)).filter x.hasTid
  let mapped := (x.allocHistory.filter (·.1 matches .map ..)).filterMap (·.2)
  let mut found := .empty
  let now := x.state.threads.get i
  let old _ := rooms.map (·.loc.map (s.mem.view (.processor i)).get)
  let owners ← lines.get
  let pages := fun (parsed : Option Elf) (base : Elf → Nat) => parsed.toList.flatMap fun e =>
  let path := options.command.head!
  let pending ← IO.lazyPure fun _ => rootPending x.state.kernel
  let plain := fun flags => hasFlags flags 0 (CLONE_FS ||| CLONE_FILES ||| CLONE_SYSVSEM)
  let profile := (cpuOf cpu).profile (if options.chip then (cpuOf cpu).evidence else .manual)
  let program := options.command.head!
  let program ← IO.FS.realPath path
  let promised := fun result => match q with
  let random := randomNat (splitmix64 options.seed.toUInt64) 2
  let ranged := [Sysno.mmap, .mprotect, .madvise, .mlock, .mlock2, .munlock, .mseal,
  let ranges := (x.vdso :: image ++ mapped).mergeSort (·.first ≤ ·.first)
  let ready := x.state.threads.numbers.filter fun i => !timing i && x.state.runnable setup i
  let rooms := (s.threads.get i).pinned.filter (·.buffer.kind == .write)
  let same := fun old => (timerOf g).isSome && timerOf old == timerOf g
  let seed := splitmix64 (options.seed + x.time).toUInt64
  let seen := x.state.seen setup.kernel i
  let sent := x.state.sent i
  let sets := asked.any ([.alarm, .setitimer, .timer_settime].contains ·.request.call)
  let setup := adjust <|
  let shares := exposed && x.state.kernel.writesFiles
  let shown : ExitStatus → Option (Bits 32 × Nat × Nat)
  let some (.found id (some (.killed ..))) := (WaitCall.ofRequest q).bind (·.outcome false a) | a
  let some (code, value, word) := child.bind (·.status) >>= shown | a
  let some call ← Outside.submit 0 (.syscall what [] false) [.lockless what .wide []]
  let some call ← Outside.submit line (procSelfMaps image s.kernel q) (forced := forced)
  let some i := parent <|> ready[uniform (ready.length - 1) seed]?
  let some k := owners.idxOf? i <|> owners.findIdx? (·.all (s.threads.get · |>.isAbsent))
  let some options := options.filter (·.command.head?.any (!·.startsWith "--")) | die usage
  let some reply ← call.wait 5000000 | die "the host does not answer"
  let target := u64At info 120
  let timing := fun i => waiting.any fun w => w.thread == i && w.request matches .timeout ..
  let told := fun key => ((x.savedAuxv.lookup key).getD 0).toNat
  let vast := Sysno.among ranged number && maxMappingPages * pageBytes < argNat args 1
  let whole := XsaveFormat.standard.extent (cpuOf leaves) (hostOf (cpuOf leaves)).xcr0.toBits
  let x := x.forget.runSlice i (splitmix64 seed) deadline (overrule (← sealed.get))
  let x := x.release i fun t => isForking t || counts t || (leaves && !t.isAbsent)
  let x ← if shares && parent.isNone then listen makers x else pure x
  let x ← writeBack sealed lines x
  let y := switchTo i s.kernel
  loop x still (exposed || sets) (nextSeed seed) last
  match (livePending x).find? same with
  match ends : x.state.ending setup i with
  match loaded : Linux.load boot (fileOf file) launch extras with
  match x.state.lastEvent.filter needsHost with
  Outside.exec 0 descriptors
  Outside.keepMappings (packWords held)
  Outside.start options.box program.toString options.stack.toUInt64 options.net
  pages (Elf.parse file) (told AT_ENTRY - ·.entry)
  request : Request
  return (List.range (data.length / 128)).foldl (init := x) fun x k =>
  return [(AT_MINSIGSTKSZ, .ofNat 64 (area + 528)), (AT_HWCAP, (leaves 1 0).edx.zext 64),
  return access x found (finds := true)
  return call
  return k.toUInt64
  return reply.result
  return unpackStrings (bytesOf data)
  sealed.modify (·.filter held.contains)
  seed : Nat := 1
  stack : Nat := 2 ^ 23
  startHost options
  thread : Nat
  threads : Nat := 64
  try begin adjust options catch e => die (toString e)
  unless changes.isEmpty do return ← listen (access x changes (finds := false))
  unless launch.valid do die "the stack limit is too small"
  unless owners[k]! == i do lines.set (owners.set! k i)
  unless ← System.FilePath.pathExists path do die s!"{path} does not exist (PATH is not searched)"
  x.tasks.all (x.queued ·.thread)
  { a with outputs := a.outputs.modifyHead (if q.call == .wait4 then fun _ => int word else info) }
  {Start : UserMachine interface State → Prop}
  | "--amx" :: rest => parse { o with amx := true } rest
  | "--box" :: box :: rest => parse { o with box } rest
  | "--chip" :: rest => parse { o with chip := true } rest
  | "--count" :: rest => parse { o with count := true } rest
  | "--cpus" :: n :: rest => do parse { o with cpus := ← upTo 8192 n } rest
  | "--net" :: rest => parse { o with net := true } rest
  | "--seed" :: seed :: rest => do parse { o with seed := ← seed.toNat? } rest
  | "--stack" :: n :: rest => do parse { o with stack := (← n.toNat?) <<< 20 } rest
  | "--threads" :: n :: rest => do parse { o with threads := ← upTo PID_MAX_LIMIT n } rest
  | .badBuffer x =>
  | .divideError => "a division error"
  | .generalProtection _ | .stackFault _ => "a protection fault"
  | .invalidOpcode => "an invalid instruction"
  | .other what => what
  | .pageFault _ { privilege := .implicit, .. } _ => "a read of a segment descriptor or gate"
  | .pageFault la .. => s!"a bad access to address {hex la.toNat}"
  | .pageFault la { kind := .execute, .. } _ => s!"a jump or vDSO call to address {hex la.toNat}"
  | .privileged => "an instruction that uses state outside the process"
  | .running r _ _, _ | _, .running r _ _ => s!" (instruction at {hex r.rip.toNat})"
  | .stuck gap => gap.words
  | .undefined =>
  | .x87Error | .simdError => "a floating-point exception"
  | [] => return (← hear x, [])
  | _ => pure ()
  | _, _ => ""
  | command => some { o with command }
  | e => s!"the processor exception with vector {e.vector.toNat}"
  | none => die s!"{program} or its dynamic linker cannot be loaded; see x86-user/docs/COVERAGE.md"
  | none => finish 0 SIGKILL
  | none => g
  | q => q
  | q@(.syscall .open_ [.input path, flags, _] _) =>
  | q@(.syscall .openat [_, .input path, flags, _] _)
  | some (.exited code) => finish (.ofBitVec code) 0
  | some (.killed signal) => finish 0 signal
  | some (.notice _ (.forked _ (some j) _)) => Outside.attachVforkChild (← line j)
  | some (.notice i (.growing number a size gained)) =>
  | some (.notice i (.mapped place)) =>
  | some (.notice i (.sigaction _ action)) => Outside.setSigchldAction (← line i) action
  | some (.notice i (.started j _)) => Outside.copyName (← line i) (← line j)
  | some (.replaced g) =>
  | some l =>
  | some old =>
  | w :: rest => do
-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-! Loads a program and runs it, with this machine as the outside world. -/
/-- `last` is how the thread left user mode. -/
/-- `lines` has the thread of each line. A new thread takes the first line that is free. -/
/-- A call without arguments, before the program starts. -/
/-- A child of `vfork` ends as in the model, though SIGKILL may reach its stand-in first. -/
/-- A request under way. -/
/-- A signal for the current process. A timer adds the count of the signal that is pending. -/
/-- Every thread is in a queue, and no handler but those of the thread library could wake it. -/
/-- Fails the calls that ask for optional parts of Linux, to map huge pages, or name a range
/-- Gives the state `last` before the step that ends the first process, once its children of
/-- Hands over the acts that it may `hear`, and the replies that come within the time allowed for
/-- Lets a caller of `runCommand` change how a run makes its choices. -/
/-- Passes on changes to files, and signals except those that would stop the process. Number zero
/-- Reads up to the first word that is not an option. -/
/-- Runs a process, then what comes of it. -/
/-- Runs the command of the options, or shows `usage` if there is none. -/
/-- SIGCHLD from Linux, which has a positive code, names the thread that made the child or, once
/-- Tells the host of stores to shared mappings, a new mapping or thread, a child of `vfork` and the
/-- The arguments or the environment of the runner, which need not be UTF-8. -/
/-- The guest's `/proc/self/maps` has addresses and rights, and names only the main stack. -/
/-- The mapped pages below the stack, in order. -/
/-- The next program has been told its descriptors, so the threads that it ends close none. -/
/-- The segments of a program that has just been loaded, and of its dynamic linker. -/
/-- The world finds or leaves bytes in files, or resizes them. -/
`vfork` have gone too, or ends in a copy of the runner. `exposed` says that a timer or a relative
abbrev Adjust := Setup State → Setup State
action for SIGCHLD. A mapping joins `sealed` if it can never be writable. Numbers of frames double
at each `fork`, so the host gets them modulo a prime. -/
def access (x : Reached setup Start) (data : ByteArray) (finds : Bool) : Reached setup Start :=
def asEnded (x : State) (q : Request) (a : SyscallReply) : SyscallReply := Id.run do
def auxiliary (leaves : Leaves) : IO Auxv := do
def begin (adjust : Adjust) (options : Options) : IO Unit := do
def describe : Exception → String
def explain (last : Thread interface κ) : StopReason → String
def handOut (x : Reached setup Start) (micros : UInt32)
def imageOf (x : State) (file linker : File) : List PageRange :=
def lineOf (s : RunState State) (i : Nat) : IO Outside.Line := do
def livePending (x : State) : List SigInfo := x.pending.filterMap x.checked
def Options.parse (o : Options) : List String → Option Options
def ownStrings (name : String) : IO (List (List Byte)) := do
def pagesBelowStack (x : State) : List Nat :=
def place : Thread interface κ → Thread interface κ → String
def procSelfMaps (x : State) : Request → Request
def query (what : Sysno) : IO U64 := do
def refusedCalls : SeccompFilter := fun number args =>
def rootPending (x : State) : List SigInfo := (rootOf x).elim [] livePending
def runCommand (usage : String) (options : Option Options) (adjust : Adjust := id) :
def send (s : RunState State) (i : Nat) (q : Request) (forced : Option U64) :
def signalOf (x : State) (info : List Byte) : SigInfo :=
def startHost (options : Options) : IO Unit := do
def toMaker (made : List (U64 × U64)) (x : State) (g : SigInfo) : SigInfo :=
def unknown (call : Sysno) : IO α := die s!"system call {call.name} cannot be passed to the host"
def unwakeable (x : State) : Bool :=
def writeBack (x : Reached setup Start) : IO (Reached setup Start) := do
each. A timed wait ends if its thread has been woken. A poll that finds nothing notices a signal.
end X86.User.Runner
gave, but `close_range` comes last. After `execve` the other threads are told to end at once, and
import X86Run.Run.Engine.NewProcess
import X86Run.Run.Engine.Pick
import X86Run.Run.Engine.Vdso
import X86Run.Run.Host.Processor
import X86Run.Run.Host.Program
import X86Run.Run.Names
import X86User.Proofs.Interp
may send a signal. A `parent` goes straight on to the birth of its child, whose stand-in would
miss what the parent heard of shared memory. -/
namespace X86.User.Runner
need no reply. -/
of over 16 GiB. -/
open Linux
partial def listen (x : Reached setup Start) : IO (Reached setup Start) := do
partial def loop (x : Reached setup Start) (waiting : List Waiting) (exposed : Bool) (seed : UInt64)
partial def runProcess (options : Options) {boot : Boot} {file : File}
says that a timer has changed. -/
structure Options where
structure Waiting where
that has ended, the oldest. `made` lists children with that thread, the newest first. -/
The oldest request comes first, since a later one may close, replace or copy the descriptor that it
variable (launch : Launch) (sealed : IO.Ref (List Nat)) (makers : IO.Ref (List (U64 × U64)))
variable (setup) in
