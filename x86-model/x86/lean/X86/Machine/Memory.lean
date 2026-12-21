-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
module

public import X86.Base.Lts
public import X86.Base.Address
public import X86.Config.Profile

/-! Shared memory with one buffer of pending stores per agent. A store joins its agent's buffer and
reaches memory in a later internal step. A load reads through its agent's buffer. An `rmw` is an
atomic read-modify-write. A processor may also copy code early, and run the copies later. -/

@[expose] public section
namespace X86

/-! ## Events -/

/-- `π` names the processors. Lean's compiled tables need some hash of agents. -/
inductive Agent (π : Type)
  | processor (i : π)
  | device (d : Nat)
  deriving DecidableEq

instance {π : Type} : Hashable (Agent π) := ⟨fun _ => 0⟩

variable {π : Type} [DecidableEq π]

def Agent.isProcessor : Agent π → Bool
  | .processor _ => true
  | .device _ => false

inductive StoreKind
  | plain | nonTemporal | string
  deriving DecidableEq

/-- A locked instruction, or the processor updating a structure that it keeps: a descriptor, a
`Lease` or the interrupt requests of a guest. -/
inductive RmwKind
  | lock | implicit
  deriving DecidableEq

/-- A fence that takes a place in the buffer. -/
inductive BufferedFence
  /-- Later stores wait for earlier stores. -/
  | sfence
  /-- Later loads and stores wait for earlier stores. -/
  | mfence
  /-- Separates the stores of two string instructions. -/
  | endString
  deriving DecidableEq

inductive Fence
  | buffered (m : BufferedFence)
  /-- Waits until no MFENCE is buffered, and orders nothing else. -/
  | lfence
  /-- Waits until the buffer is empty. -/
  | drain
  /-- Drops prefetched code. -/
  | discardPrefetch
  /-- Drops the prefetched code that the agent has rewritten. Every jump does this. -/
  | discardRewritten

/-- One indivisible exchange between an agent and the memory system. -/
inductive MemEvent
  | load (bytes : Bytes)
  | store (kind : StoreKind) (bytes : Bytes)
  | rmw (who : RmwKind) (changes : List ByteUpdate)
  | fence (f : Fence)
  /-- `none` if the fetch fails on an outdated copy. -/
  | fetch (loc : Loc) (val : Option (List Byte))
  | prefetch (a : PAddr)
  /-- The page walker reads an entry; `faults` if a data access faults on it. -/
  | walkRead (faults : Bool) (bytes : Bytes)
  /-- The page walker sets a flag in a table entry. Prefetched copies miss it. SDM 3A 5.8. -/
  | walkUpdate (changes : List ByteUpdate)

inductive DeviceAccess
  | load (bytes : Bytes)
  | store (kind : StoreKind) (bytes : Bytes)
  | rmw (changes : List ByteUpdate)
  | fence (f : Fence)

def DeviceAccess.event : DeviceAccess → MemEvent
  | .load bytes => .load bytes
  | .store kind bytes => .store kind bytes
  | .rmw changes => .rmw .lock changes
  | .fence f => .fence f

/-- A step serves an event for an agent, or is internal. An agent waits until it is served, so
the memory of a machine must serve every kind of event. -/
abbrev MemorySystem (π : Type) (State : Type) := Lts (Agent π × Option MemEvent) State

/-! ## State -/

inductive BufferEntry
  | write (kind : StoreKind) (bytes : Bytes)
  | fence (m : BufferedFence)

/-- A code byte fetched early. -/
structure Prefetched where
  addr : PAddr
  val : Byte
  /-- The bytes below it in its aligned 8, read with it, nearest first. -/
  below : Bytes
  /-- The agent holding the copy has since written this address. -/
  rewritten : Bool
  /-- A write that fetching may miss has since changed this address. -/
  missed : Bool
  /-- The agent's last write here, or one buffered when the copy was made, was non-temporal. -/
  streamed : Bool

structure Memory (π : Type) where
  contents : Contents
  /-- Oldest entry first. -/
  buffer : Table (Agent π) (List BufferEntry)
  /-- Newest copy first. -/
  prefetched : Table (Agent π) (List Prefetched)

/-- Memory with these contents, nothing buffered and nothing prefetched. -/
def Memory.initial (contents : Contents) : Memory π :=
  ⟨contents, Table.const [], Table.const []⟩

/-! ## Store buffers -/

def BufferEntry.bytes : BufferEntry → Bytes
  | .write _ bytes => bytes
  | .fence _ => []

def BufferEntry.isFence (m : BufferedFence) : BufferEntry → Bool
  | .write _ _ => false
  | .fence k => k == m

def BufferEntry.isWrite (kind : StoreKind) : BufferEntry → Bool
  | .write k _ => k == kind
  | .fence _ => false

/-- Fetches are sure to see the entry. SDM 1 10.4.6.2, APM 2 7.5.2. -/
def BufferEntry.snooped (e : BufferEntry) : Bool := !e.isWrite .nonTemporal

/-- Whether two kinds of entry may leave the buffer out of order. -/
def BufferEntry.unordered (p : Profile) : BufferEntry → BufferEntry → Bool
  | .fence .sfence, _ | _, .fence .sfence | .fence .mfence, _ | _, .fence .mfence => false
  | .write .nonTemporal _, _ | _, .write .nonTemporal _ => p.allows .nonTemporalStoresReorder
  | .write .string _, .write .string _ => p.allows .stringStoresReorder
  | .write .plain _, _ | _, .write .plain _ | .fence .endString, _ | _, .fence .endString => false

def BufferEntry.passes (p : Profile) (young old : BufferEntry) : Bool :=
  young.unordered p old && !overlap young.bytes.loc old.bytes.loc

/-- The newest of `stores` that overlaps `loc`, if any, covers all of it. -/
def forwardsWhole (stores : List Bytes) (loc : Loc) : Bool :=
  (stores.reverse.find? (overlap loc ·.loc)).all fun newest => loc.all (newest.loc.contains ·)

namespace Memory
variable (p : Profile) (m : Memory π) (i : Agent π)

def pending : List Bytes := (m.buffer.get i).map BufferEntry.bytes

/-- Memory as agent `i` sees it, through its own buffer. -/
def view : Contents := .ofFn fun a => (m.pending i).foldl (byteAfter a) (m.contents.get a)

def overwrite (bytes : Bytes) : Memory π := { m with contents := m.contents.write bytes }

def setBuffer (q : List BufferEntry) : Memory π := { m with buffer := m.buffer.set i q }

def enqueue (e : BufferEntry) : Memory π := m.setBuffer i (m.buffer.get i ++ [e])

