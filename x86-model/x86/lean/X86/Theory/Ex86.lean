-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
module

public import X86.Machine.Memory

/-! The reference: x86-TSO (Sewell et al., CACM 2010) with non-temporal stores and SFENCE, as in the
storage machine of Ex86 (Raad et al., POPL 2022, Fig. 9) on write-back memory, where a locked
instruction is one step. Unlike the papers, a location is a byte and one access may name several,
there are no cache flushes, and there are string stores, which follow the profile (SDM 3A 11.2.4.1).
Events and contents are those of `Memory`. -/

@[expose] public section
namespace X86
variable {π : Type} [DecidableEq π] (p : Profile)

inductive Ex86Entry
  | write (bytes : Bytes)
  | nonTemporal (bytes : Bytes)
  | string (bytes : Bytes)
  | sfence
  | endString

def Ex86Entry.bytes : Ex86Entry → Bytes
  | .write bytes | .nonTemporal bytes | .string bytes => bytes
  | .sfence | .endString => []

/-- `young` may leave the buffer before `old`. -/
def Ex86Entry.passes : (young old : Ex86Entry) → Bool
  | .sfence, _ | _, .sfence => false
  | .nonTemporal x, y => !overlap x.loc y.bytes.loc
  | x, .nonTemporal y => !overlap x.bytes.loc y.loc
  | .string x, .string y => p.allows .stringStoresReorder && !overlap x.loc y.loc
  | .write _, _ | _, .write _ | .endString, _ | _, .endString => false

/-- The event that puts an entry in the buffer. -/
def Ex86Entry.event : Ex86Entry → MemEvent
  | .write bytes => .store .plain bytes
  | .nonTemporal bytes => .store .nonTemporal bytes
  | .string bytes => .store .string bytes
  | .sfence => .fence (.buffered .sfence)
  | .endString => .fence (.buffered .endString)

structure Ex86 (π : Type) where
  contents : Contents
  /-- Oldest entry first. -/
  buffer : Table (Agent π) (List Ex86Entry)

namespace Ex86
variable (s : Ex86 π) (i : Agent π)

def idle (mem : Contents) : Ex86 π := { contents := mem, buffer := Table.const [] }

inductive Serve : MemEvent → Ex86 π → Prop
  | load (bytes : Bytes)
      (current : (s.contents.write ((s.buffer.get i).flatMap Ex86Entry.bytes)).holds bytes) :
      Serve (.load bytes) s
  | enqueue (x : Ex86Entry) :
      Serve x.event { s with buffer := s.buffer.set i (s.buffer.get i ++ [x]) }
  | rmw (changes : List ByteUpdate) (empty : s.buffer.get i = [])
      (current : s.contents.holds (oldBytes changes)) :
      Serve (.rmw .lock changes) { s with contents := s.contents.write (newBytes changes) }
  | mfence (empty : s.buffer.get i = []) : Serve (.fence (.buffered .mfence)) s
  | drain (empty : s.buffer.get i = []) : Serve (.fence .drain) s
  | lfence : Serve (.fence .lfence) s

inductive Internal : Ex86 π → Prop
  | propagate (older : List Ex86Entry) (x : Ex86Entry) (newer : List Ex86Entry)
      (held : s.buffer.get i = older ++ x :: newer) (ready : older.all (x.passes p)) :
      Internal { contents := s.contents.write x.bytes, buffer := s.buffer.set i (older ++ newer) }
  /-- A string store is written and stays in the buffer, to be written again. -/
