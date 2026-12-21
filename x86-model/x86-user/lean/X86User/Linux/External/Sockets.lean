-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
module

public import X86User.Linux.External.Marshal

/-! Calls on sockets that need more than a row of the table. -/

@[expose] public section
namespace X86.User.Linux

/-- Linux reads how much room there is for the sender's address after it has stored the data. -/
def recvfrom (args : List U64) (world : M U64) : M U64 := do
  let buffer : Buffer := ⟨args.getD 1 0#64, argNat args 2, .write⟩
  let apart := disjointFrom (args.getD 5 0#64) 4 buffer && !(← get).sharedAt (argNat args 5) 4
  demand (argNat args 4 == 0 || apart)
  world

/-- `a` holds the length of a buffer, then its address. -/
def listInterfaces (i : Nat) (fd command a : U64) : M U64 := do
  external i .ioctl [fd, command, u64At (← pinRead a 16) 8, a]

/-- The size of the buffer, which starts with the question. -/
def ethtoolBytes (buffer : U64) : M Nat := do
  let question ← pinReadU32 buffer
  if question == ETHTOOL_GLINKSETTINGS then
    return 48 + 12 * (Bits.ofBytes 8 (← pinRead (buffer + 15#64) 1)).toNat
  else if question == ETHTOOL_GPERMADDR then
    return 8 + min (← pinReadU32 (buffer + 4#64)) 32
  else
    orUnmodelled ([(ETHTOOL_GSET, 44), (ETHTOOL_GDRVINFO, 196), (ETHTOOL_GWOL, 20),
      (ETHTOOL_GLINK, 8), (ETHTOOL_GRINGPARAM, 36), (ETHTOOL_GTSO, 8), (ETHTOOL_GUFO, 8),
      (ETHTOOL_GGSO, 8), (ETHTOOL_GFLAGS, 8), (ETHTOOL_GGRO, 8), (ETHTOOL_GRXRINGS, 192),
      (ETHTOOL_GCHANNELS, 36), (ETHTOOL_GET_TS_INFO, 44)].lookup question)

def ethtool (i : Nat) (fd command a : U64) : M U64 := do
  let buffer := u64At (← pinRead a 40) 16
  external i .ioctl [fd, command, buffer, a, Bits.ofNat 64 (← ethtoolBytes buffer)]

/-- The number of instructions at `a` is followed by their address. -/
def attachFilter (i : Nat) (a : U64) (args : List U64) : M U64 := do
  let header ← pinRead a 16
  external i .setsockopt ((args.set 3 (u64At header 8)).set 5 ((Bits.ofBytes 16 header).zext 64))

structure Msghdr where
  (name nameSize iov iovlen control controlSize flags : U64)
  buffers : List Buffer

def pinMsghdr (a : U64) : M Msghdr := do
  let header ← pinRead a 56
  let word := fun n => u64At header (8 * n)
  let buffers ← importIovec (word 2) (word 3).toNat .read
  pure ⟨word 0, word 1, word 2, word 3, word 4, word 5, word 6, buffers⟩

def Msghdr.worldArgs (m : Msghdr) (fd flags : U64) : List U64 :=
  let length := if m.name == 0#64 then 0#64 else m.nameSize
  [fd, m.iov, m.iovlen, flags, m.name, length, m.control, m.controlSize]

def sendmsg (i : Nat) (fd a flags : U64) : M U64 := do
  external i .sendmsg ((← pinMsghdr a).worldArgs fd flags)

/-- The model stores the time left after each message, and Linux after the last. So the time limit
must lie outside the message and outside shared memory. -/
def demandLimitApart (m : Msghdr) (a limit : U64) : M Unit := do
  let parts : List Buffer := [⟨a, 64, .write⟩, ⟨m.iov, 16 * m.buffers.length, .read⟩,
    ⟨m.name, m.nameSize.field 0 32, .write⟩, ⟨m.control, m.controlSize.toNat, .write⟩]
  demand ((parts ++ m.buffers).all (disjointFrom limit 16) && !(← get).sharedAt limit.toNat 16)

/-- A call that starts again reads the header and the pairs again. -/
