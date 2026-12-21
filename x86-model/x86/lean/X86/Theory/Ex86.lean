

























      (allowed : p.allows .repeatedStores) : Internal { s with contents := s.contents.write bytes }
      (current : (s.contents.write ((s.buffer.get i).flatMap Ex86Entry.bytes)).holds bytes) :
      (current : s.contents.holds (oldBytes changes)) :
      (held : s.buffer.get i = older ++ .string bytes :: newer)
      (held : s.buffer.get i = older ++ x :: newer) (ready : older.all (x.passes p)) :
      (ready : older.all (Ex86Entry.passes p (.string bytes)))
      (∀ i, eventsOf i k ++ late i = owed i ++ eventsOf i seen) ∧
      Internal { contents := s.contents.write x.bytes, buffer := s.buffer.set i (older ++ newer) }
      k.filter (·.2.immediate) = seen.filter (·.2.immediate)
      Serve (.load bytes) s
      Serve (.rmw .lock changes) { s with contents := s.contents.write (newBytes changes) }
      Serve x.event { s with buffer := s.buffer.set i (s.buffer.get i ++ [x]) }
    (h : List (Agent π × MemEvent)) : Prop :=
    (owed : Agent π → List MemEvent) : Prop :=
    ∀ i, (s.buffer.get i).map Ex86Entry.event ++ owed i = (m.buffered i).filterMap (·.within shared)
    ∃ k last late, (ex86Memory p).Trace s k last ∧ last.Trails shared final late ∧
  (h.filter (·.1 == i)).map (·.2)
  (m.buffer.get i).map BufferEntry.event
  (∀ a, shared a → s.contents.get a = m.contents.get a) ∧
  /-- A string store is written and stays in the buffer, to be written again. -/
  /-- Oldest entry first. -/
  buffer : Table (Agent π) (List Ex86Entry)
  contents : Contents
  let seen := h.filterMap fun x => (x.2.within shared).map fun e => (x.1, e)
  m.contents = s.contents ∧ ∀ i, m.buffered i = (s.buffer.get i).map Ex86Entry.event
  | .endString => .fence (.buffered .endString)
  | .fence .discardPrefetch | .fence .discardRewritten => none
  | .fence f => some (.fence f)
  | .fence m => .fence (.buffered m)
  | .load _ | .rmw _ _ | .fence _ | .fetch _ _ | .prefetch _ | .walkRead _ _
  | .load _ | .store _ _ | .rmw .lock _ | .fence _ | .fetch _ _ | .prefetch _
  | .load bytes => some (.load (bytes.filter (shared ·.1)))
  | .nonTemporal bytes => .store .nonTemporal bytes
  | .nonTemporal x, y => !overlap x.loc y.bytes.loc
  | .rmw .implicit _ | .fetch _ _ | .prefetch _ | .walkRead _ _ | .walkUpdate _ => none
  | .rmw .implicit changes | .walkUpdate changes => newBytes changes
  | .rmw .lock changes => some (.rmw .lock (changes.filter (shared ·.addr)))
  | .sfence => .fence (.buffered .sfence)
  | .sfence | .endString => []
  | .sfence, _ | _, .sfence => false
  | .store _ _ | .fence (.buffered _) => false
  | .store kind bytes => some (.store kind (bytes.filter (shared ·.1)))
  | .string bytes => .store .string bytes
  | .string x, .string y => p.allows .stringStoresReorder && !overlap x.loc y.loc
  | .walkRead _ _ => []
  | .walkUpdate _ => true
  | .write _, _ | _, .write _ | .endString, _ | _, .endString => false
  | .write bytes => .store .plain bytes
  | .write bytes | .nonTemporal bytes | .string bytes => bytes
  | .write kind bytes => .store kind bytes
  | drain (empty : s.buffer.get i = []) : Serve (.fence .drain) s
  | endString
  | enqueue (x : Ex86Entry) :
  | lfence : Serve (.fence .lfence) s
  | load (bytes : Bytes)
  | mfence (empty : s.buffer.get i = []) : Serve (.fence (.buffered .mfence)) s
  | nonTemporal (bytes : Bytes)
  | propagate (older : List Ex86Entry) (x : Ex86Entry) (newer : List Ex86Entry)
  | repeatStore (older : List Ex86Entry) (bytes : Bytes) (newer : List Ex86Entry)
  | rmw (changes : List ByteUpdate) (empty : s.buffer.get i = [])
  | s, (i, none) => s.Internal p i
  | s, (i, some e) => s.Serve i e
  | sfence
  | string (bytes : Bytes)
  | write (bytes : Bytes)
  | x, .nonTemporal y => !overlap x.bytes.loc y.loc
  ∀ (s : Ex86 π) (owed : Agent π → List MemEvent), s.Trails shared initial owed →
-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-! ## Comparing a run with the reference on the bytes in `shared` -/
/-! The reference: x86-TSO (Sewell et al., CACM 2010) with non-temporal stores and SFENCE, as in the
/-- `young` may leave the buffer before `old`. -/
/-- An event that the reference knows, cut down to the shared bytes. -/
/-- Both hold the same shared bytes, and what memory has buffered for them is the reference's buffer
/-- From any state that trails `initial`, the reference serves what `h` does to the shared bytes,
/-- The event takes effect at once, and does not join a buffer. -/
/-- The event that buffered an entry. -/
/-- The event that puts an entry in the buffer. -/
/-- The same contents, and the same stores and fences waiting. -/
/-- What is written in a way that the reference does not know. -/
@[expose] public section
def BufferEntry.event : BufferEntry → MemEvent
def Bytes.outside (shared : PAddr → Bool) (bytes : Bytes) : Bool := !bytes.loc.any shared
def eventsOf {α : Type} (i : Agent π) (h : List (Agent π × α)) : List α :=
def Ex86.Trails (s : Ex86 π) (shared : PAddr → Bool) (m : Memory π)
def Ex86Entry.bytes : Ex86Entry → Bytes
def Ex86Entry.event : Ex86Entry → MemEvent
def Ex86Entry.passes : (young old : Ex86Entry) → Bool
def Ex86Follows (shared : PAddr → Bool) (initial final : Memory π)
def ex86Memory (p : Profile) : MemorySystem π (Ex86 π)
def idle (mem : Contents) : Ex86 π := { contents := mem, buffer := Table.const [] }
def MemEvent.foreign : MemEvent → Bytes
def MemEvent.immediate : MemEvent → Bool
def MemEvent.within (shared : PAddr → Bool) : MemEvent → Option MemEvent
def Memory.buffered (m : Memory π) (i : Agent π) : List MemEvent :=
def Memory.Mirrors (m : Memory π) (s : Ex86 π) : Prop :=
end Ex86
end X86
Events and contents are those of `Memory`. -/
except what is `late`, and then trails `final`. Each agent's events keep their order, after those
followed by `owed`, which it has not yet served. An idle reference may owe everything. -/
inductive Ex86Entry
inductive Internal : Ex86 π → Prop
inductive Serve : MemEvent → Ex86 π → Prop
instruction is one step. Unlike the papers, a location is a byte and one access may name several,
module
namespace Ex86
namespace X86
owed, and so do the `immediate` events of all agents. -/
public import X86.Machine.Memory
storage machine of Ex86 (Raad et al., POPL 2022, Fig. 9) on write-back memory, where a locked
structure Ex86 (π : Type) where
there are no cache flushes, and there are string stores, which follow the profile (SDM 3A 11.2.4.1).
variable (s : Ex86 π) (i : Agent π)
variable {π : Type} [DecidableEq π] (p : Profile)
