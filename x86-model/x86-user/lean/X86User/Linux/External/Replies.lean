-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
module

public import X86User.Abi.Commands
public import X86User.Linux.Descriptors
public import X86User.Linux.Monad

/-! How the result and the bytes written depend on each other and on the arguments. These rules are
part of the rows. They hold if no buffer faults and those written lie apart in private memory. -/

@[expose] public section
namespace X86.User.Linux

/-- A call and its reply. Bytes are listed by argument. -/
structure Answered where
  /-- The state at the start or, for `FileUse.ends`, at the reply with the table that held since. -/
  before : State
  words : List U64
  inputs : List (List Byte)
  outputs : List (List Byte)
  result : U64

namespace Answered
variable (r : Answered)

def word (arg : Nat) : U64 := r.words.getD arg 0#64

def number (arg : Nat) : Nat := (r.word arg).toNat

def flag (arg mask : Nat) : Bool := has (r.word arg) (Bits.ofNat 64 mask)

def failed : Bool := isErrno r.result

def input (arg : Nat) : List Byte := r.inputs.getD arg []

def output (arg : Nat) : List Byte := r.outputs.getD arg []

/-- What was read, with the output in its place. -/
def after (arg : Nat) : List Byte := r.output arg ++ (r.input arg).drop (r.output arg).length

def kept (arg : Nat) : Bool := r.after arg == r.input arg

/-- An `int` of `after`. -/
def int (arg offset : Nat) : Nat := (u64At (r.after arg) offset).field 0 32

def long (arg offset : Nat) : Nat := (u64At (r.after arg) offset).toNat

/-- If `done`, a buffer that is not null gets this many bytes and they fit. Else it is kept. -/
def fills (done : Bool) (arg bytes : Nat) (fits : Bool) : Bool :=
  if done && r.word arg != 0#64 then (r.output arg).length == bytes && fits else r.kept arg

/-! ## Times -/

/-- Seconds that are not negative, then a fraction below `parts`. -/
def normalTime (parts : Nat) (time : List Byte) : Bool :=
  !(u64At time 0).msb && (u64At time 8).toNat <ᵇ parts

/-- What is left of a sleep is written if it is to go on, perhaps at an earlier start. -/
def sleepLeft (arg : Nat) : Bool :=
  r.fills (!r.kept arg || errnoOf r.result == ERESTART_RESTARTBLOCK) arg 16
    (normalTime (10 ^ 9) (r.output arg))

/-- No limit means no result of zero. A valid limit stays valid. -/
def timeLeft (arg parts : Nat) : Bool :=
  if r.word arg == 0#64 then r.result != 0#64
  else !normalTime parts (r.input arg) || normalTime parts (r.after arg)

/-- A negative number of milliseconds means no limit. -/
def timesOut (arg : Nat) : Bool := r.result != 0#64 || !(r.word arg).bit 31

/-! ## Waits for descriptors -/

def count : Nat := if r.failed then 0 else r.result.toNat

/-- Pieces of one size, each as a number. -/
def pieces (size : Nat) (bytes : List Byte) : (count : Nat) → List U64
  | .zero => []
  | .succ count => u64At (bytes.take size) 0 :: pieces size (bytes.drop size) count

/-- Nothing for a negative descriptor. `POLLNVAL` alone for one that is not found. Else what was
asked, errors and hang-ups. -/
def answers (asked found : U64) : Bool :=
  let n := asked.field 0 32
  if asked.bit 31 then found == 0#64
  else if r.before.notFound n false then found.toNat == POLLNVAL
  else (found.toNat == POLLNVAL && (r.before.fdInfo n).access.isNone)
    || Bits.subsetOf found ((asked >>> 32) ||| Bits.ofNat 64 (POLLERR + POLLHUP))

/-- No one else can change the entries of a poll, each page of which the call writes. -/
def steady : Bool := r.before.spaceThreads.length == 1 && r.number 0 % pageBytes + 8 ≤ᵇ pageBytes

/-- The result counts the entries with events. -/
def polled : Bool :=
