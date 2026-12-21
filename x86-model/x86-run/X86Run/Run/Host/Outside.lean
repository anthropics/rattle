-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import X86User.Linux.External.Marshal
import X86User.Linux.External.Sockets

/-! The host as the outside world: it answers requests by making the call (`host.c`). -/
namespace X86.User.Outside
open Linux

/-- A host thread that makes one call at a time. Each guest thread has its own until it ends. -/
abbrev Line := UInt64

/-- Confines writes to `box`, or to nowhere if it is empty, and opens the lines up to `threads`. The
guest is told that it is `program`, with a stack limit of `stack` bytes, on `cpus` processors. With
`net` its sockets may reach other programs. Call once. -/
@[extern "host_start"]
opaque start (box program : @& String) (stack : UInt64) (net : Bool) (threads cpus : UInt64) :
  BaseIO Unit

/-- Leaves all inherited descriptors but 2 to the guest, so that peers see it close them. -/
@[extern "host_yield"] opaque releaseDescriptors : BaseIO Unit

/-- Ends the runner and the guest, by a signal unless it is zero. -/
@[extern "host_end"] opaque finish (status signal : UInt8) : BaseIO Unit

/-- Ends the call the line is blocked in, as a signal does. Returns as `submit` does. -/
@[extern "host_interrupt"] opaque interrupt (line : Line) : BaseIO Unit

/-- The signals that the runner ignored or blocked when it started. -/
@[extern "host_inherited"] opaque inherited (ignored : Bool) : BaseIO UInt64

/-- New signals for the guest, in 128 bytes each. The last word names a thread or child of `vfork`,
or is zero. -/
@[extern "host_hear"] opaque newSignals : BaseIO ByteArray

/-- Where a request for `clone` leaves the stand-in of the child, past the last line. -/
@[extern "host_lines"] opaque newChild : BaseIO Line

/-- Requests on the line go to the first line of the new stand-in. -/
@[extern "host_attach_vfork_child"] opaque attachVforkChild (line : Line) : BaseIO Unit

/-- If the line has a stand-in of its own, a copy of the runner takes it away. True in the copy. -/
@[extern "host_fork_runner"] opaque forkRunner (line : Line) : BaseIO Bool

/-- Copies of the runner take turns with shared memory. A turn starts with a look for changes. -/
@[extern "host_turn"] opaque sharedMemoryTurn (starts : Bool) : BaseIO Unit

/-- The guest took the signal of a timer. -/
@[extern "host_taken"] opaque timerSignalTaken (timer count : UInt32) : BaseIO Unit

/-- Waits up to `micros` microseconds for the end of the call. -/
@[extern "host_answered"] private opaque answered (line : Line) (micros : UInt32) : BaseIO Bool

/-- The frame may have been written since the last time this was asked. -/
@[extern "host_renewed"] opaque mayBeDirty (frame : UInt64) (page : ByteArray) : BaseIO Bool

/-- This processor's EAX, EBX, ECX or EDX (parts 0 to 3) after CPUID. -/
@[extern "host_cpuid"] opaque cpuid (leaf subleaf : UInt32) (part : UInt8) : BaseIO UInt32

/-- This machine's vDSO, or nothing. -/
@[extern "host_vdso"] opaque vdso : BaseIO ByteArray

@[extern "host_exec"] private opaque become (line : Line) (kept : @& ByteArray) : BaseIO Unit
@[extern "host_room_address"] private opaque roomAddress (line arg : UInt64) : BaseIO UInt64
@[extern "host_put"] private opaque put (line arg : UInt64) (bytes : @& ByteArray) : BaseIO Unit
@[extern "host_get"] private opaque get (line arg size : UInt64) : BaseIO ByteArray
@[extern "host_ask"] private opaque post (line number a b c d e f : UInt64) : BaseIO Unit
@[extern "host_result"] private opaque result (line : Line) : BaseIO UInt64
@[extern "host_raised"] private opaque raised (line : Line) : BaseIO UInt64
@[extern "host_maps"] private opaque maps (number a b : UInt64) (page : @& ByteArray) :
  BaseIO ByteArray

/-- The bytes a line holds for each argument (`ROOM` in `host.c`). -/
private def room : Nat := 2 ^ 23

private def putBytes (line : Line) (arg : Nat) (bytes : List Byte) : BaseIO Unit :=
  put line arg.toUInt64 ⟨((bytes.take room).map UInt8.ofBitVec).toArray⟩

private def getBytes (line : Line) (arg size : Nat) : BaseIO (List Byte) := do
  let bytes ← get line arg.toUInt64 (min size room).toUInt64
  return bytes.toList.map (·.toBitVec)

/-- Puts in room `arg` (address, length) pairs that divide room `data`. -/
private def putPairs (line : Line) (arg data : Nat) (sizes : List Nat) : BaseIO Unit := do
  let address := (← roomAddress line data.toUInt64).toNat
  let ends := sizes.scanl (fun used size => min (used + size) room) 0
  let words := (ends.zip ends.tail).flatMap fun (a, b) => [address + a, b - a]
  putBytes line arg (words.flatMap fun x => (Bits.ofNat 64 x).toBytes)

/-- Puts the header of a message in room 7, and gives the arguments of the call. -/
private def putHeader (line : Line) (receives : Bool) (w : Array UInt64) :
    BaseIO (Array UInt64) := do
  let length ← if receives then (u64At · 0) <$> getBytes line 5 4 else pure w[5]!.toBitVec
  let header := [w[4]!, .ofBitVec length, w[1]!, w[2]!, w[6]!, w[7]!, 0]
  putBytes line 7 (header.flatMap (Bits.toBytes ·.toBitVec))
  return #[w[0]!, ← roomAddress line 7, w[3]!]

/-- Moves what `recvmsg` wrote in the header to the rooms of its parts. -/
private def splitHeader (line : Line) : BaseIO Unit := do
  let header ← getBytes line 7 56
  for (arg, offset) in [(5, 8), (8, 40), (9, 48)] do putBytes line arg (header.drop offset)

/-- Fills the rooms for argument `i`. The data of pairs lie in the room of their count. -/
private def pack (line : Line) (i : Nat) : Param → Arg → BaseIO Unit
  | .cString, .input text | .taskName, .input text => putBytes line i (text ++ [0])
  | .inIovec count, .input data => putBytes line count data
  | .iovcnt pairs, .input data =>
    putPairs line pairs i ((List.range (data.length / 8)).map fun k => (u64At data (8 * k)).toNat)
  | _, .input data => putBytes line i data
  | _, .fileOffset file offset => putBytes line i (file.toBytes ++ offset.toBytes)
  | _, _ => pure ()

/-- What the call wrote for argument `i`. `done` is its result, if it succeeded. -/
private def unpack (line : Line) (call : Sysno) (done : Option Nat) (interrupted : Bool)
    (i : Nat) : Param → Arg → BaseIO (Option (List Byte))
  | .inout _, .input old | .fdSet _, .input old => getBytes line i old.length
  | .pollfds _, .input old => do
    return ((← getBytes line i old.length).zipIdx.filter (6 ≤ ·.2 % 8)).map (·.1)
  | .outPartial _, .output size =>
    let slept := call matches .nanosleep | .clock_nanosleep && !interrupted
    getBytes line i (if slept || (call == .wait4 && done.getD 0 == 0) then 0 else size)
  | .outCounted _ item, .output size | .outOrCount _ item, .output size =>
    getBytes line i (min size (done.getD 0 * item))
  | .outSizedBy length, .output size => do
    let full := Bits.ofBytes 32 (← getBytes line length 4)
    getBytes line i (if done.isSome then min size full.toNat else 0)
  | .outPartialSized _, .output size => do
    let control := u64At (← getBytes line 8 8) 0
    let used := if call == .recvmsg then control.toNat else size
    getBytes line i <| done.elim 0 fun n =>
      if call matches .recvfrom | .prctl then min n size else used
  | .outShaped .., .output _ | .outReceived _, .output _ => getBytes line i (done.getD 0)
  | .outIovec count, .output size | .outIovecPartial count, .output size =>
    getBytes line count (min size (done.getD 0))
  | _, .output size => getBytes line i (if done.isSome then size else 0)
  | _, _ => pure none

/-- Lowers a count to what the rooms hold. A long transfer becomes a short one. -/
private def lowerCount (words : Array UInt64) : Param × Arg → Array UInt64
  | (_, .value _) | (_, .fault) => words
  | (.iovcnt pairs, .input data) => words.set! (pairs + 1) (data.length / 8).toUInt64
  | (.inCounted count, _) | (.inSized count, _) | (.inout (.nodes count), _) | (.fdSet count, _)
  | (.outReceived count, _) | (.outPartialSized count, _) | (.inArray (.nodes count), _)
  | (.outShaped count _, _) =>
    words.modify count (min room.toUInt64)
  | (.outCounted count item, _) | (.outOrCount count item, _)
  | (.inArray (.items count item), _) =>
    words.modify count (min (room / item).toUInt64)
  | (.pollfds count, _) => words.modify count (min (room / 8).toUInt64)
  | _ => words

/-! The requests of `confine.h` and `maps.h` reuse the numbers of calls that are not passed to the
host. -/

private abbrev FETCH := Sysno.fork
private abbrev CHOOSE := Sysno.arch_prctl
private abbrev LIST := Sysno.rt_sigreturn
private abbrev SHOW := Sysno.vfork
private abbrev REAP := Sysno.rt_sigaction
private abbrev NAME := Sysno.mmap
private abbrev GROW := Sysno.brk
private abbrev READ := Sysno.mremap
private abbrev LET_GO := Sysno.munmap
private abbrev KEEP := Sysno.pause
private abbrev PLACE := Sysno.mprotect
private abbrev STORE := Sysno.madvise
private abbrev PUNCH := Sysno.mlock
private abbrev REPORT := Sysno.mincore

/-- The requests above that the guest waits for, and `clone` and `futex`. -/
private def ownSignatures : List Signature :=
  [.lockless NAME .wide [], .lockless READ (.infallible .wide) [.long, .outCounted 2 1],
   .lockless LET_GO (.infallible .wide) [.inStruct 0], .lockless SHOW .small [.inSized 1],
   .lockless .clone .wide [.long, .optional (.outEvenOnError 4)], .lockless PUNCH .zero [],
   .lockless .futex .small
     [.inStruct 16, .int, .int, .perhaps (.inStruct 16), .perhaps (.inStruct 16), .int]]

/-- The model passes on `madvise` only to make a hole in a mapped file. Files are read for a mapping
in small parts, to save memory. Such requests go to `mapsLine`, the last line. -/
private def onHost (line mapsLine : Line) : Request → Line × Sysno × List Arg
  | .syscall .madvise args _ => (mapsLine, PUNCH, args)
  | .syscall call args _ => (line, call, args)
  | .openMapping size prot flags fd offset =>
    (mapsLine, NAME, [(~~~line).toBitVec, size, prot, flags, fd, offset].map .value)
  | .readMapping _ _ left =>
    let size := min left (2 ^ 20)
    (mapsLine, READ, [.value (~~~line).toBitVec, .output size, .value (.ofNat 64 size)])
  | .releaseMappings numbers =>
