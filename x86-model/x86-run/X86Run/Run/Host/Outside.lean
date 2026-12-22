
























































      if call matches .recvfrom | .prctl then min n size else used
      putBytes line i bytes
      x matches (_, .fault) && !x matches (.inCounted _, _) | (.outReceived _, _) then
     [.inStruct 16, .int, .int, .perhaps (.inStruct 16), .perhaps (.inStruct 16), .int]]
    (i : Nat) : Param → Arg → BaseIO (Option (List Byte))
    (line, .clock_nanosleep, [flag !realtime, flag absolute, .input time, .value 0])
    (mapsLine, LET_GO, [.input [], .value 0])
    (mapsLine, LET_GO, [.input bytes, .value (.ofNat 64 numbers.length)])
    (mapsLine, NAME, [(~~~line).toBitVec, size, prot, flags, fd, offset].map .value)
    (mapsLine, READ, [.value (~~~line).toBitVec, .output size, .value (.ofNat 64 size)])
    (old : Unit → List (List Byte) := fun _ => []) : BaseIO (Option Pending) := do
    (trim · ++ outputs.drop sets)
    (w.getD 5 0)
    [EINTR, ERESTARTSYS].contains (errnoOf found)
    BaseIO (Array UInt64) := do
    ExceptT U64 BaseIO ByteArray := do
    ExceptT U64 BaseIO ByteArray := do
    for (_, i) in given.zipIdx.reverse.filter (·.1 matches .output _), bytes in old () do
    Functor.discard (result line)
    getBytes line count (min size (done.getD 0))
    getBytes line i (if done.isSome then min size full.toNat else 0)
    getBytes line i (if slept || (call == .wait4 && done.getD 0 == 0) then 0 else size)
    getBytes line i (min size (done.getD 0 * item))
    getBytes line i <| done.elim 0 fun n =>
    let bytes := numbers.flatMap (Bits.ofNat 64 · |>.toBytes)
    let control := u64At (← getBytes line 8 8) 0
    let flag := fun b => Arg.value (.ofBool 64 b)
    let flags := if let some (.input how) := given[k]? then u64At how 0 else words.getD k 0
    let full := Bits.ofBytes 32 (← getBytes line length 4)
    let size := min left (2 ^ 20)
    let slept := call matches .nanosleep | .clock_nanosleep && !interrupted
    let used := if call == .recvmsg then control.toNat else size
    List (List Byte) :=
    match arg with
    offset.toUInt64 0 0
    personality.toNat &&& (ADDR_NO_RANDOMIZE + ADDR_COMPAT_LAYOUT) == ADDR_NO_RANDOMIZE
    post line Sysno.prctl.number.toUInt64 command.toUInt64 (← roomAddress source 0) 0 0 0 0
    putBytes line (given.length - 1) (given.flatMap (·.contents))
    putBytes line 6 ((old ()).getD 2 [])
    putPairs line pairs i ((List.range (data.length / 8)).map fun k => (u64At data (8 * k)).toNat)
    return ((← getBytes line i old.length).zipIdx.filter (6 ≤ ·.2 % 8)).map (·.1)
    return none
    return none
    return some { line, number, args, forced := negErrno EFAULT }
    unless [O_RDONLY, O_WRONLY, O_RDWR, O_PATH].contains (accessOf flags) do return none
    unpack p.line p.number done interrupted i use arg
    w ← putHeader line (number == .recvmsg) w
    words.modify count (min (room / item).toUInt64)
    words.modify count (min room.toUInt64)
    | .fault => pure 1
    | .value v => pure v
    | _ => (·.toBitVec) <$> roomAddress line i.toUInt64
   .lockless .clone .wide [.long, .optional (.outEvenOnError 4)], .lockless PUNCH .zero [],
   .lockless .futex .small
   .lockless LET_GO (.infallible .wide) [.inStruct 0], .lockless SHOW .small [.inSized 1],
  (!·.isEmpty) <$> maps PLACE.number.toUInt64 (~~~line) (number.elim (-1) (·.toUInt64)) .empty
  (sizes.find? fun size => ((trim size).flatMap Answered.members).length == count).elim outputs
  -- A sleep that is cut before it begins has all its time left.
  .syscall SHOW [.input text, .value (.ofNat 64 text.length), flags] false
  /-- A result to give without making the call. -/
  /-- As `Result.cutErrors` gives them. -/
  /-- Outputs that are known already. -/
  [.lockless NAME .wide [], .lockless READ (.infallible .wide) [.long, .outCounted 2 1],
  admits : U64 → Bool := fun _ => true
  args : List (Param × Arg)
  BaseIO ByteArray
  BaseIO Unit
  become line ⟨(kept.flatMap (Bits.ofNat 32 · |>.toBytes.map .ofBitVec)).toArray⟩
  call.call matches .getdents | .getdents64 || call.params.any (· matches .outPartial _)
  for (arg, offset) in [(5, 8), (8, 40), (9, 48)] do putBytes line arg (header.drop offset)
  for (line, command) in [(source, PR_GET_NAME), (target, PR_SET_NAME)] do
  for (use, arg) in args, i in [:10] do pack line i use arg
  forced : Option U64
  Functor.discard (aboutPath line CHOOSE path)
  Functor.discard (maps GROW.number.toUInt64 (~~~line) number.toUInt64 offsetAndSize)
  Functor.discard (maps KEEP.number.toUInt64 (numbers.size / 8).toUInt64 0 numbers)
  Functor.discard (result line)
  if (given.drop 8).contains (.value noMessages) || given.getD 11 (.value 0) != .value 0 then
  if [.sendmsg, .recvmsg].contains number then
  if args.any fun x =>
  if forced.any (call.result.allows words ·) then return some { line, number, args, forced }
  if isErrno count.toBitVec then throw count.toBitVec else get line 0 (4 * count)
  if isErrno size.toBitVec then throw size.toBitVec else get line 1 size
  if let (.outPartialSized _, .output _) := args.getD 6 (.int, .value 0) then
  if let .returns _ (.opened k) _ := call.fds then
  if missed then outputs.map fun x => if x.length == 28 then zeros x else [] else outputs
  if more.isEmpty then pure data else readExecutable line path (data ++ more)
  if number == .futex && stores.contains (argNat words 1 % FUTEX_PRIVATE_FLAG.toNat) then
  if number == .futex_waitv then return none
  if number matches .nanosleep | .clock_nanosleep then
  if p.number == .recvmsg && p.forced.isNone then splitHeader p.line
  if skips call then
  interrupts : Option (List Errno) := none
  knownOutputs : List (List Byte) := []
  let (line, number, given) := onHost line ((← newChild) - 1) q
  let address := (← roomAddress line data.toUInt64).toNat
  let admits := call.result.allows words
  let args := (call.params.map (·.core)).zip given
  let bytes ← get line arg.toUInt64 (min size room).toUInt64
  let count ← result line
  let done := if isErrno word then none else some word.toNat
  let ends := sizes.scanl (fun used size => min (used + size) room) 0
  let found ← p.forced.getDM ((·.toBitVec) <$> result p.line)
  let header := [w[4]!, .ofBitVec length, w[1]!, w[2]!, w[6]!, w[7]!, 0]
  let header ← getBytes line 7 56
  let inside := (p.interrupts.bind (·.head?)).filter fun _ =>
  let interrupted := [EINTR, ERESTART_RESTARTBLOCK].contains (errnoOf word)
  let interrupts := call.result.cutErrors
  let length ← if receives then (u64At · 0) <$> getBytes line 5 4 else pure w[5]!.toBitVec
  let missed := failed || outputs.any fun x => x.length == 28 && x.head? == some 0
  let more ← aboutPath line FETCH path data.size
  let mut w := args.foldl lowerCount (words.map UInt64.ofBitVec).toArray
  let number := ([(Sysno.sendmmsg, .sendmsg), (.recvmmsg, .recvmsg)].lookup number).getD number
  let number ← if p.forced.isSome then pure 0 else raised p.line
  let outputs := if p.number == .waitid then waitidOutputs done.isNone outputs else outputs
  let outputs := outputs.map (if p.forced.isSome then [] else ·)
  let outputs := trimSets p.args word.toNat outputs
  let outputs ← p.args.zipIdx.filterMapM fun ((use, arg), i) =>
  let personality ← result line
  let sets := args.countP (· matches (.fdSet _, .input _))
  let size ← result line
  let sizes := (List.range 24).reverse.map (8 * 2 ^ ·)
  let some call := (ownSignatures ++ rows).find? (·.accepts number (words ++ [0])) | return none
  let stores := [FUTEX_WAKE_OP, FUTEX_LOCK_PI, FUTEX_UNLOCK_PI, FUTEX_TRYLOCK_PI, FUTEX_LOCK_PI2]
  let trim := fun size => (outputs.take sets).map (·.take size)
  let word := fun offset => UInt64.ofBitVec (u64At action offset)
  let word := inside.elim found negErrno
  let words := (ends.zip ends.tail).flatMap fun (a, b) => [address + a, b - a]
  let words ← given.mapIdxM fun i arg =>
  let zeros := fun (x : List Byte) => x.mapIdx fun k b => if k / 4 == 3 then b else 0
  line : Line
  maps STORE.number.toUInt64 (.ofBitVec file) (page * pageBytes).toUInt64 bytes
  number : Sysno
  p.interrupts.elim (p.admits (negErrno EINTR)) (!·.isEmpty)
  post line call.number.toUInt64 (← roomAddress line 0) (← roomAddress line 1) room.toUInt64
  post line LIST.number.toUInt64 (← roomAddress line 0) (room / 4).toUInt64 0 0 0 0
  post line number.number.toUInt64 (w.getD 0 0) (w.getD 1 0) (w.getD 2 0) (w.getD 3 0) (w.getD 4 0)
  post line REAP.number.toUInt64 (word 0) (word 8) 0 0 0 0
  post line Sysno.personality.number.toUInt64 0xFFFFFFFF 0 0 0 0 0
  put line arg.toUInt64 ⟨((bytes.take room).map UInt8.ofBitVec).toArray⟩
  putBytes line 0 (path ++ [0])
  putBytes line 7 (header.flatMap (Bits.toBytes ·.toBitVec))
  putBytes line arg (words.flatMap fun x => (Bits.ofNat 64 x).toBytes)
  return #[w[0]!, ← roomAddress line 7, w[3]!]
  return bytes.toList.map (·.toBitVec)
  return personality < 2 ^ 32 &&
  return some { line, number, args, forced := none, interrupts, admits }
  return some ⟨word, p.knownOutputs ++ outputs, signal number.toNat⟩
  unless ← pure p.forced.isSome <||> answered p.line micros do return none
  | (.inArray (.items count item), _) =>
  | (.inCounted count, _) | (.inSized count, _) | (.inout (.nodes count), _) | (.fdSet count, _)
  | (.iovcnt pairs, .input data) => words.set! (pairs + 1) (data.length / 8).toUInt64
  | (.outCounted count item, _) | (.outOrCount count item, _)
  | (.outReceived count, _) | (.outPartialSized count, _) | (.inArray (.nodes count), _)
  | (.outShaped count _, _) =>
  | (.pollfds count, _) => words.modify count (min (room / 8).toUInt64)
  | (_, .value _) | (_, .fault) => words
  | .cString, .input text | .taskName, .input text => putBytes line i (text ++ [0])
  | .execve .. | .openSegment .. | .syncAtExit | .abandon | .threadId | .changed .. =>
  | .inIovec count, .input data => putBytes line count data
  | .inout _, .input old | .fdSet _, .input old => getBytes line i old.length
  | .iovcnt pairs, .input data =>
  | .openMapping size prot flags fd offset =>
  | .outCounted _ item, .output size | .outOrCount _ item, .output size =>
  | .outIovec count, .output size | .outIovecPartial count, .output size =>
  | .outPartial _, .output size =>
  | .outPartialSized _, .output size => do
  | .outShaped .., .output _ | .outReceived _, .output _ => getBytes line i (done.getD 0)
  | .outSizedBy length, .output size => do
  | .pollfds _, .input old => do
  | .readMapping _ _ left =>
  | .releaseMappings numbers =>
  | .syscall .madvise args _ => (mapsLine, PUNCH, args)
  | .syscall call args _ => (line, call, args)
  | .timeout realtime absolute time =>
  | _ => words
  | _, .fileOffset file offset => putBytes line i (file.toBytes ++ offset.toBytes)
  | _, .input data => putBytes line i data
  | _, .output size => getBytes line i (if done.isSome then size else 0)
  | _, _ => pure ()
  | _, _ => pure none
-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-! ## Mapped files. Their bytes come as `put` in `maps.c` describes. -/
/-! ## Programs, by the requests of `confine.h` -/
/-! The host as the outside world: it answers requests by making the call (`host.c`). -/
/-! The requests of `confine.h` and `maps.h` reuse the numbers of calls that are not passed to the
/-- A call the host has been asked to make. -/
/-- A file that may be run. -/
/-- A host thread that makes one call at a time. Each guest thread has its own until it ends. -/
/-- A new thread gets the name of its creator. -/
/-- A request to open a file with this text. -/
/-- Confines writes to `box`, or to nowhere if it is empty, and opens the lines up to `threads`. The
/-- Copies of the runner take turns with shared memory. A turn starts with a look for changes. -/
/-- Ends all calls, closes all descriptors but these, which are in order, and goes over to the
/-- Ends the call the line is blocked in, as a signal does. Returns as `submit` does. -/
/-- Ends the runner and the guest, by a signal unless it is zero. -/
/-- Fills the rooms for argument `i`. The data of pairs lie in the room of their count. -/
/-- If the line has a stand-in of its own, a copy of the runner takes it away. True in the copy. -/
/-- Leaves all inherited descriptors but 2 to the guest, so that peers see it close them. -/
/-- Lowers a count to what the rooms hold. A long transfer becomes a short one. -/
/-- Makes a call on an idle line, if a row covers it and the runner has its form. `q` has the shape
/-- More of the file of this mapping will be read on this line. -/
/-- Moves what `recvmsg` wrote in the header to the rooms of its parts. -/
/-- New signals for the guest, in 128 bytes each. The last word names a thread or child of `vfork`,
/-- Only the mappings with these numbers are left. -/
/-- Puts in room `arg` (address, length) pairs that divide room `data`. -/
/-- Puts the header of a message in room 7, and gives the arguments of the call. -/
/-- Requests on the line go to the first line of the new stand-in. -/
/-- Sets of descriptors are written only as far as the table reaches, where `count` bits are set. -/
/-- Some of the changes that the guest has not seen. -/
/-- The action for SIGCHLD decides whether children wait to be collected. -/
/-- The bytes a line holds for each argument (`ROOM` in `host.c`). -/
/-- The call may skip bytes of a buffer, as `getdents64` does between entries. -/
/-- The descriptors that a new program would keep, in four bytes each. -/
/-- The errors with which the confinement turns calls down. -/
/-- The file that was read on this line is mapped under this number, or will not be. The result says
/-- The frame may have been written since the last time this was asked. -/
/-- The guest took the signal of a timer. -/
/-- The model passes on `madvise` only to make a hole in a mapped file. Files are read for a mapping
/-- The personality turns ASLR off and keeps the usual layout. -/
/-- The requests above that the guest waits for, and `clone` and `futex`. -/
/-- The signals that the runner ignored or blocked when it started. -/
/-- This machine's vDSO, or nothing. -/
/-- This processor's EAX, EBX, ECX or EDX (parts 0 to 3) after CPUID. -/
/-- Waits up to `micros` microseconds for the end of the call. -/
/-- Waits up to `micros` microseconds for the reply. Once it has come the line is idle. -/
/-- What the call wrote for argument `i`. `done` is its result, if it succeeded. -/
/-- Where a request for `clone` leaves the stand-in of the child, past the last line. -/
/-- With no child there are zeros around a gap, also if the call was cut before it began, and no use
/-- Writes a page back, and gives the bytes that were new. -/
@[extern "host_answered"] private opaque answered (line : Line) (micros : UInt32) : BaseIO Bool
@[extern "host_ask"] private opaque post (line number a b c d e f : UInt64) : BaseIO Unit
@[extern "host_attach_vfork_child"] opaque attachVforkChild (line : Line) : BaseIO Unit
@[extern "host_cpuid"] opaque cpuid (leaf subleaf : UInt32) (part : UInt8) : BaseIO UInt32
@[extern "host_end"] opaque finish (status signal : UInt8) : BaseIO Unit
@[extern "host_exec"] private opaque become (line : Line) (kept : @& ByteArray) : BaseIO Unit
@[extern "host_fork_runner"] opaque forkRunner (line : Line) : BaseIO Bool
@[extern "host_get"] private opaque get (line arg size : UInt64) : BaseIO ByteArray
@[extern "host_hear"] opaque newSignals : BaseIO ByteArray
@[extern "host_inherited"] opaque inherited (ignored : Bool) : BaseIO UInt64
@[extern "host_interrupt"] opaque interrupt (line : Line) : BaseIO Unit
@[extern "host_lines"] opaque newChild : BaseIO Line
@[extern "host_maps"] private opaque maps (number a b : UInt64) (page : @& ByteArray) :
@[extern "host_put"] private opaque put (line arg : UInt64) (bytes : @& ByteArray) : BaseIO Unit
@[extern "host_raised"] private opaque raised (line : Line) : BaseIO UInt64
@[extern "host_renewed"] opaque mayBeDirty (frame : UInt64) (page : ByteArray) : BaseIO Bool
@[extern "host_result"] private opaque result (line : Line) : BaseIO UInt64
@[extern "host_room_address"] private opaque roomAddress (line arg : UInt64) : BaseIO UInt64
@[extern "host_start"]
@[extern "host_taken"] opaque timerSignalTaken (timer count : UInt32) : BaseIO Unit
@[extern "host_turn"] opaque sharedMemoryTurn (starts : Bool) : BaseIO Unit
@[extern "host_vdso"] opaque vdso : BaseIO ByteArray
@[extern "host_yield"] opaque releaseDescriptors : BaseIO Unit
`net` its sockets may reach other programs. Call once. -/
`perform` gives it. `old` is what its rooms hold, the last first. Returns when every call under way
abbrev Line := UInt64
def changes : BaseIO ByteArray := maps REPORT.number.toUInt64 0 0 .empty
def copyName (source target : Line) : BaseIO Unit := do
def descriptors (line : Line) : ExceptT U64 BaseIO ByteArray := do
def exec (line : Line) (kept : List Nat) : BaseIO Unit :=
def fixedLayout (line : Line) : BaseIO Bool := do
def growing (line : Line) (number : Nat) (offsetAndSize : ByteArray) : BaseIO Unit :=
def keepMappings (numbers : ByteArray) : BaseIO Unit :=
def mapped (line : Line) (number : Option Nat) : BaseIO Bool :=
def openText (text : List Byte) (flags : Arg) : Request :=
def Pending.canBeCut (p : Pending) : Bool :=
def Pending.wait (p : Pending) (micros : UInt32) : BaseIO (Option SyscallReply) := do
def refusals : List Errno := [EPERM, EACCES, EMFILE, ENOSYS, EOPNOTSUPP]
def selectExecutable (line : Line) (path : List Byte) : ExceptT U64 BaseIO Unit :=
def setSigchldAction (line : Line) (action : List Byte) : BaseIO Unit := do
def signal (number : Nat) : Option Nat := if number == 0 then none else number
def submit (line : Line) (q : Request) (rows := Signature.external) (forced : Option U64 := none)
def writeBack (file : U64) (page : Nat) (bytes : ByteArray) : BaseIO ByteArray :=
end X86.User.Outside
guest is told that it is `program`, with a stack limit of `stack` bytes, on `cpus` processors. With
has ended or is blocked. -/
host. -/
import X86User.Linux.External.Marshal
import X86User.Linux.External.Sockets
in small parts, to save memory. Such requests go to `mapsLine`, the last line. -/
namespace X86.User.Outside
of resources. -/
opaque start (box program : @& String) (stack : UInt64) (net : Bool) (threads cpus : UInt64) :
open Linux
or is zero. -/
partial def readExecutable (line : Line) (path : List Byte) (data := ByteArray.empty) :
private abbrev CHOOSE := Sysno.arch_prctl
private abbrev FETCH := Sysno.fork
private abbrev GROW := Sysno.brk
private abbrev KEEP := Sysno.pause
private abbrev LET_GO := Sysno.munmap
private abbrev LIST := Sysno.rt_sigreturn
private abbrev NAME := Sysno.mmap
private abbrev PLACE := Sysno.mprotect
private abbrev PUNCH := Sysno.mlock
private abbrev READ := Sysno.mremap
private abbrev REAP := Sysno.rt_sigaction
private abbrev REPORT := Sysno.mincore
private abbrev SHOW := Sysno.vfork
private abbrev STORE := Sysno.madvise
private def aboutPath (line : Line) (call : Sysno) (path : List Byte) (offset := 0) :
private def getBytes (line : Line) (arg size : Nat) : BaseIO (List Byte) := do
private def lowerCount (words : Array UInt64) : Param × Arg → Array UInt64
private def onHost (line mapsLine : Line) : Request → Line × Sysno × List Arg
private def ownSignatures : List Signature :=
private def pack (line : Line) (i : Nat) : Param → Arg → BaseIO Unit
private def putBytes (line : Line) (arg : Nat) (bytes : List Byte) : BaseIO Unit :=
private def putHeader (line : Line) (receives : Bool) (w : Array UInt64) :
private def putPairs (line : Line) (arg data : Nat) (sizes : List Nat) : BaseIO Unit := do
private def room : Nat := 2 ^ 23
private def skips (call : Signature) : Bool :=
private def splitHeader (line : Line) : BaseIO Unit := do
private def trimSets (args : List (Param × Arg)) (count : Nat) (outputs : List (List Byte)) :
private def unpack (line : Line) (call : Sysno) (done : Option Nat) (interrupted : Bool)
private def waitidOutputs (failed : Bool) (outputs : List (List Byte)) : List (List Byte) :=
program that was chosen on the line. -/
structure Pending where
that the mapping can never be writable. -/
