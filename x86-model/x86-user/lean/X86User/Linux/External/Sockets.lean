























      (ETHTOOL_GCHANNELS, 36), (ETHTOOL_GET_TS_INFO, 44)].lookup question)
      (ETHTOOL_GGSO, 8), (ETHTOOL_GFLAGS, 8), (ETHTOOL_GGRO, 8), (ETHTOOL_GRXRINGS, 192),
      (ETHTOOL_GLINK, 8), (ETHTOOL_GRINGPARAM, 36), (ETHTOOL_GTSO, 8), (ETHTOOL_GUFO, 8),
      match (result.toNat == totalSize m.buffers) != (← chance .batchIrregular) with
      match ← noTimeLeft limit with
      store (a + 56#64) (result.slice 0 32).toBytes
      store (a + 56#64) (result.slice 0 32).toBytes
      unpinReads
      | false => pure (sent + 1#64)
      | false => receiveEach i fd limit later later (a + 64#64) (received + 1#64) left
      | true => pure (received + 1#64)
      | true => sendEach i fd flags (a + 64#64) (sent + 1#64) left
    && disjointFrom m.iov (16 * m.buffers.length) control
    a + 40#64, a + 48#64, received, limit]
    let args := m.worldArgs fd (flags ||| (m.flags &&& Bits.ofNat 64 MSG_EOR))
    let m ← pinMsghdr a
    match ← (external i .sendmmsg (args ++ [sent])).attempt with
    match ← (receiveOne i .recvmmsg fd a flags received limit).attempt with
    orUnmodelled ([(ETHTOOL_GSET, 44), (ETHTOOL_GDRVINFO, 196), (ETHTOOL_GWOL, 20),
    pin (a + 56#64) 4
    pin (a + 56#64) 4
    return 48 + 12 * (Bits.ofBytes 8 (← pinRead (buffer + 15#64) 1)).toNat
    return 8 + min (← pinReadU32 (buffer + 4#64)) 32
    | .error error => endBatch received error
    | .error error => endBatch sent error
    | .ok result => do
    | .ok result => do
    ⟨m.name, m.nameSize.field 0 32, .write⟩, ⟨m.control, m.controlSize.toNat, .write⟩]
  (name nameSize iov iovlen control controlSize flags : U64)
  [fd, m.iov, m.iovlen, flags, m.name, length, m.control, m.controlSize]
  buffers : List Buffer
  demand ((parts ++ m.buffers).all (disjointFrom limit 16) && !(← get).sharedAt limit.toNat 16)
  demand (apart && !(← get).sharedAt a.toNat 56)
  demand (argNat args 4 == 0 || apart)
  else
  else if question == ETHTOOL_GPERMADDR then
  else receiveEach i fd limit later first a 0#64 count
  else sendEach i fd flags a 0#64 (min count UIO_MAXIOV)
  external i .ioctl [fd, command, buffer, a, Bits.ofNat 64 (← ethtoolBytes buffer)]
  external i .ioctl [fd, command, u64At (← pinRead a 16) 8, a]
  external i .sendmsg ((← pinMsghdr a).worldArgs fd flags)
  external i .setsockopt ((args.set 3 (u64At header 8)).set 5 ((Bits.ofBytes 16 header).zext 64))
  external i call [fd, m.iov, m.iovlen, flags, m.name, nameSizeAt, m.control, m.controlSize,
  failIf (count == 0 && fd.bit 31 && flags == 0#64 && limit == 0#64) EBADF
  failIf (count == 0 && fd.bit 31 && flags == 0#64) EBADF
  if count == 0 then emptyBatch i .recvmmsg fd first [0#64, 0#64, noMessages, limit]
  if count == 0 then emptyBatch i .sendmmsg fd flags [noMessages]
  if done == 0#64 then fail error else pure done
  if limit == 0#64 then pure false else do return (← pinRead limit 16).all (· == 0#8)
  if question == ETHTOOL_GLINKSETTINGS then
  let apart := (control :: m.buffers).all (disjointFrom a 56)
  let apart := disjointFrom (args.getD 5 0#64) 4 buffer && !(← get).sharedAt (argNat args 5) 4
  let buffer : Buffer := ⟨args.getD 1 0#64, argNat args 2, .write⟩
  let buffer := u64At (← pinRead a 40) 16
  let buffers ← importIovec (word 2) (word 3).toNat .read
  let control : Buffer := ⟨m.control, m.controlSize.toNat, .write⟩
  let first := flags &&& ~~~Bits.ofNat 64 MSG_WAITFORONE
  let header ← pinRead a 16
  let header ← pinRead a 56
  let later := if first == flags then flags else first ||| Bits.ofNat 64 MSG_DONTWAIT
  let length := if m.name == 0#64 then 0#64 else m.nameSize
  let m ← pinMsghdr a
  let nameSizeAt := if m.name == 0#64 then 0#64 else a + 8#64
  let parts : List Buffer := [⟨a, 64, .write⟩, ⟨m.iov, 16 * m.buffers.length, .read⟩,
  let question ← pinReadU32 buffer
  let word := fun n => u64At header (8 * n)
  pure ⟨word 0, word 1, word 2, word 3, word 4, word 5, word 6, buffers⟩
  returnZero (void (external i call ([fd, 0#64, 0#64, flags, 0#64, 0#64, 0#64, 0#64] ++ last)))
  when (limit != 0#64) (demandLimitApart m a limit)
  world
  | .succ left => do
  | .succ left => do
  | .zero => pure received
  | .zero => pure sent
-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-! Calls on sockets that need more than a row of the table. -/
/-- `a` holds the length of a buffer, then its address. -/
/-- A call that starts again reads the header and the pairs again. -/
/-- An error ends the call, which fails with it only if `done` is zero. -/
/-- Each header is followed by the number of bytes received. -/
/-- Each header is followed by the number of bytes sent. A short message usually ends the call. -/
/-- It has nulls for a header. `last` are the arguments after the control data. -/
/-- Linux reads how much room there is for the sender's address after it has stored the data. -/
/-- The model stores the time left after each message, and Linux after the last. So the time limit
/-- The number done in a batch of no messages. -/
/-- The number of instructions at `a` is followed by their address. -/
/-- The size of the buffer, which starts with the question. -/
@[expose] public section
abbrev endBatch (done : U64) (error : Errno) : M U64 :=
abbrev noMessages : U64 := ~~~0#64
def attachFilter (i : Nat) (a : U64) (args : List U64) : M U64 := do
def demandLimitApart (m : Msghdr) (a limit : U64) : M Unit := do
def emptyBatch (i : Nat) (call : Sysno) (fd flags : U64) (last : List U64) : M U64 :=
def ethtool (i : Nat) (fd command a : U64) : M U64 := do
def ethtoolBytes (buffer : U64) : M Nat := do
def listInterfaces (i : Nat) (fd command a : U64) : M U64 := do
def Msghdr.worldArgs (m : Msghdr) (fd flags : U64) : List U64 :=
def noTimeLeft (limit : U64) : M Bool :=
def pinMsghdr (a : U64) : M Msghdr := do
def receiveEach (i : Nat) (fd limit later flags a received : U64) : (left : Nat) → M U64
def receiveOne (i : Nat) (call : Sysno) (fd a flags received limit : U64) : M U64 := do
def recvfrom (args : List U64) (world : M U64) : M U64 := do
def recvmmsg (i : Nat) (fd a : U64) (count : Nat) (flags limit : U64) : M U64 := do
def recvmsg (i : Nat) (fd a flags : U64) : M U64 := receiveOne i .recvmsg fd a flags 0#64 0#64
def sendEach (i : Nat) (fd flags a sent : U64) : (left : Nat) → M U64
def sendmmsg (i : Nat) (fd a : U64) (count : Nat) (flags : U64) : M U64 := do
def sendmsg (i : Nat) (fd a flags : U64) : M U64 := do
end X86.User.Linux
module
must lie outside the message and outside shared memory. -/
namespace X86.User.Linux
public import X86User.Linux.External.Marshal
structure Msghdr where
