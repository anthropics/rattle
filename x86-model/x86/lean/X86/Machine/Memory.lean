

































































          (who.noticed changes))
        ((m.land (i.isProcessor && who == .lock) (newBytes changes)).noteWrites i .plain
       rewritten := streamed, missed := false, streamed := streamed } :: m.prefetched.get i)
      && (m.avoids i loc || (p.allows .markPassesStore && !m.fenced i)))
      (allowed : p.allows .repeatedStores) (string : e.isWrite .string) :
      (current : (m.view i).holds bytes) : Serve (.load bytes) m
      (current : m.contents.holds (oldBytes changes)) :
      (current : m.contents.holds (oldBytes changes)) :
      (current : m.contents.holds bytes) : Serve (.walkRead faults bytes) m
      (first : bytes = x.bytes.take bytes.length) :
      (held : m.buffer.get i = older ++ e :: newer) (ready : older.all (e.passes p))
      (held : m.buffer.get i = older ++ e :: newer) (ready : older.all (e.passes p)) :
      (held : m.prefetched.get i = newer ++ x :: older) (fresh : x.rewritten = false)
      (kept : (loc.flatMap (m.stale i)).any (!·.rewritten)) : Serve (.fetch loc none) m
      (kept : (loc.flatMap (m.stale i)).any (·.rewritten)) : Serve (.fetch loc none) m
      (kept : m.unsettled i loc || (loc.flatMap (m.stale i)).any (·.streamed)) :
      (ready : m.canRmw p i (changes.map (·.addr)) who)
      Internal ((m.land i.isProcessor e.bytes).setBuffer i (older ++ newer))
      Internal (m.land i.isProcessor e.bytes)
      Serve (.fetch bytes.loc (some (bytes.map (·.2)))) (m.afterFetch i newer older)
      Serve (.fetch loc (m.fetched i loc)) (m.afterFetch i [] (m.prefetched.get i))
      Serve (.fetch loc (m.fetched i loc)) m
      Serve (.fetch loc none) m
      Serve (.rmw who changes)
      Serve (.store kind bytes) ((m.enqueue i (.write kind bytes)).noteWrites i kind bytes.loc)
      Serve (.walkRead faults bytes) m
      Serve (.walkUpdate changes) (m.land (noticed := false) (newBytes changes))
    (p.allows .markKeepsBuffer
    ({ addr := a, val := (m.codeView i).get a, below := below
    below := if overlap loc x.below.loc then [] else x.below }
    missed := x.missed && !loc.contains x.addr
    rewritten := x.rewritten || loc.contains x.addr
    streamed := if loc.contains x.addr then kind == .nonTemporal else x.streamed
  !m.fenced i && (p.allows .partialForwarding || forwardsWhole (m.pending i) loc)
  (m.buffer.get i).any fun e => !e.snooped && overlap loc e.bytes.loc
  (m.prefetched.get i).filter fun x => x.addr == a && x.val != (m.view i).get a
  (stores.reverse.find? (overlap loc ·.loc)).all fun newest => loc.all (newest.loc.contains ·)
  -- ## Code
  -- ## Data
  -- ## Page walks
  .ofFn fun a => stores.foldl (byteAfter a) (m.contents.get a)
  /-- `none` if the fetch fails on an outdated copy. -/
  /-- A string store is written and stays in the buffer, to be written again. -/
  /-- A write that fetching may miss has since changed this address. -/
  /-- An entry leaves the buffer. -/
  /-- As `fetch`, but no copy is dropped. -/
  /-- Drops prefetched code. -/
  /-- Drops the prefetched code that the agent has rewritten. Every jump does this. -/
  /-- Fail on a stale copy that it has rewritten. -/
  /-- Fail on a stale copy that the agent has not rewritten. -/
  /-- Fetch from a copy that is not `rewritten`. It is dropped, as are older copies that are neither
  /-- Fetch from memory, or fail if a copy of a fetched byte has missed a write. -/
  /-- Later loads and stores wait for earlier stores. -/
  /-- Later stores wait for earlier stores. -/
  /-- Newest copy first. -/
  /-- Oldest entry first. -/
  /-- SDM 1 10.4.6.2, 3A 14.3.1, APM 2 7.5.2. -/
  /-- SDM 3A 11.2.3.1, APM 2 7.3.1. -/
  /-- Separates the stores of two string instructions. -/
  /-- The agent holding the copy has since written this address. -/
  /-- The agent's last write here, or one buffered when the copy was made, was non-temporal. -/
  /-- The bytes below it in its aligned 8, read with it, nearest first. -/
  /-- The page walker reads an entry; `faults` if a data access faults on it. -/
  /-- The page walker sets a flag in a table entry. Prefetched copies miss it. SDM 3A 5.8. -/
  /-- Waits until no MFENCE is buffered, and orders nothing else. -/
  /-- Waits until the buffer is empty. -/
  `rewritten` nor `missed`. -/
  addr : PAddr
  below : Bytes
  buffer : Table (Agent π) (List BufferEntry)
  contents : Contents
  deriving DecidableEq
  deriving DecidableEq
  deriving DecidableEq
  deriving DecidableEq
  if (loc.flatMap (m.stale i)).any (·.missed) then none else some (loc.map (m.view i).get)
  let below := (List.range (a % 8)).map fun k => (a - 1 - k, (m.view i).get (a - 1 - k))
  let changed := Bytes.loc (bytes.filter fun y => y.2 != m.contents.get y.1)
  let stores := ((m.buffer.get i).filter (·.snooped)).map BufferEntry.bytes
  let streamed := m.unsettled i [a]
  m.drained i ||
  m.prefetched.map (·.map (·.miss changed))
  m.setPrefetched i
  m.setPrefetched i ((m.prefetched.get i).filter fun x => !x.rewritten || x.streamed)
  m.setPrefetched i ((m.prefetched.get i).map (·.note kind loc))
  m.setPrefetched i (newer ++ older.filter fun x => x.rewritten || x.missed)
  missed : Bool
  prefetched : Table (Agent π) (List Prefetched)
  rewritten : Bool
  streamed : Bool
  val : Byte
  young.unordered p old && !overlap young.bytes.loc old.bytes.loc
  { m with prefetched := m.prefetched.set i copies }
  { m.overwrite bytes with prefetched := if noticed then m.prefetched else m.markMissed bytes }
  { x with
  { x with missed := x.missed || loc.contains x.addr }
  | .device _ => false
  | .fence .sfence, _ | _, .fence .sfence | .fence .mfence, _ | _, .fence .mfence => false
  | .fence _ => []
  | .fence _ => false
  | .fence f => .fence f
  | .fence k => k == m
  | .implicit => []
  | .implicit => m.drained i || (p.allows .postingKeepsBuffer && m.avoids i loc)
  | .load bytes => .load bytes
  | .lock => changes.map (·.addr)
  | .lock => m.drained i
  | .processor _ => true
  | .rmw changes => .rmw .lock changes
  | .store kind bytes => .store kind bytes
  | .write .nonTemporal _, _ | _, .write .nonTemporal _ => p.allows .nonTemporalStoresReorder
  | .write .plain _, _ | _, .write .plain _ | .fence .endString, _ | _, .fence .endString => false
  | .write .string _, .write .string _ => p.allows .stringStoresReorder
  | .write _ _ => false
  | .write _ bytes => bytes
  | .write k _ => k == kind
  | buffered (k : BufferedFence) : Serve (.fence (.buffered k)) (m.enqueue i (.fence k))
  | buffered (m : BufferedFence)
  | device (d : Nat)
  | discardPrefetch
  | discardPrefetch : Serve (.fence .discardPrefetch) (m.setPrefetched i [])
  | discardRewritten
  | discardRewritten : Serve (.fence .discardRewritten) (m.dropRewritten i)
  | drain
  | drain (ready : m.drained i) : Serve (.fence .drain) m
  | endString
  | fence (f : Fence)
  | fence (f : Fence)
  | fence (m : BufferedFence)
  | fetch (loc : Loc) (val : Option (List Byte))
  | fetch (loc : Loc) :
  | fetchEarly (newer : List Prefetched) (x : Prefetched) (older : List Prefetched) (bytes : Bytes)
  | fetchKeeping (loc : Loc) (allowed : p.allows .patchUndefined) :
  | fetchPatched (loc : Loc) (allowed : p.allows .patchUndefined)
  | fetchRewritten (loc : Loc) (allowed : p.allows .staleOwnCode)
  | fetchUnsettled (loc : Loc) (allowed : p.allows .streamedCodeMissed)
  | lfence
  | lfence (ready : m.fenced i = false) : Serve (.fence .lfence) m
  | load (bytes : Bytes)
  | load (bytes : Bytes)
  | load (bytes : Bytes) (ready : m.canLoad p i bytes.loc)
  | lock | implicit
  | m, (i, none) => m.Internal p i
  | m, (i, some e) => m.Serve p i e
  | mfence
  | plain | nonTemporal | string
  | prefetch (a : PAddr)
  | prefetch (a : PAddr) : Serve (.prefetch a) (m.addPrefetched i a)
  | processor (i : π)
  | propagate (older : List BufferEntry) (e : BufferEntry) (newer : List BufferEntry)
  | repeatStore (older : List BufferEntry) (e : BufferEntry) (newer : List BufferEntry)
  | rmw (changes : List ByteUpdate)
  | rmw (who : RmwKind) (changes : List ByteUpdate)
  | rmw (who : RmwKind) (changes : List ByteUpdate)
  | sfence
  | store (kind : StoreKind) (bytes : Bytes)
  | store (kind : StoreKind) (bytes : Bytes)
  | store (kind : StoreKind) (bytes : Bytes) :
  | walkRead (faults : Bool) (bytes : Bytes)
  | walkRead {faults : Bool} (bytes : Bytes) (current : (m.view i).holds bytes) :
  | walkReadPastBuffer {faults : Bool} (bytes : Bytes) (allowed : p.allows (skipChoice faults))
  | walkUpdate (changes : List ByteUpdate)
  | walkUpdate (changes : List ByteUpdate) (ready : m.canWalkUpdate p i (changes.map (·.addr)))
  | write (kind : StoreKind) (bytes : Bytes)
  ⟨contents, Table.const [], Table.const []⟩
-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-! ## Code fetched early -/
/-! ## Events -/
/-! ## How memory answers events -/
/-! ## State -/
/-! ## Store buffers -/
/-! Shared memory with one buffer of pending stores per agent. A store joins its agent's buffer and
/-- `π` names the processors. Lean's compiled tables need some hash of agents. -/
/-- A code byte fetched early. -/
/-- A fence that takes a place in the buffer. -/
/-- A jump drops the copies that its stores outdated, unless these were non-temporal.
/-- A locked instruction, or the processor updating a structure that it keeps: a descriptor, a
/-- A non-temporal store to `loc` is still buffered. -/
/-- A step serves an event for an agent, or is internal. An agent waits until it is served, so
/-- A write reaches memory. Unless it is `noticed`, the copies of the bytes it changes miss it. -/
/-- After a fetch, `older` copies remain only if `rewritten` or `missed`. -/
/-- All copies, once `bytes` are written unnoticed. -/
/-- Fetches are sure to see the entry. SDM 1 10.4.6.2, APM 2 7.5.2. -/
/-- Memory `m` serves an event of agent `i`, with the memory after it. -/
/-- Memory as agent `i` sees it, through its own buffer. -/
/-- Memory through the buffered stores that fetches are sure to see. -/
/-- Memory with these contents, nothing buffered and nothing prefetched. -/
/-- No buffered store overlaps `loc`. -/
/-- One indivisible exchange between an agent and the memory system. -/
/-- Reads of the page walker are outside the ordering rules. SDM 3A 11.2.3.1, APM 2 7.3.1. -/
/-- The bytes agent `i` fetches, or `none` if a copy missed a write. -/
/-- The bytes whose prefetched copies notice an update. Fetching may miss a descriptor's flags. -/
/-- The copies of byte `a` that differ from the `view`. -/
/-- The copy after its own agent writes `loc`. -/
/-- The newest of `stores` that overlaps `loc`, if any, covers all of it. -/
/-- Whether two kinds of entry may leave the buffer out of order. -/
@[expose] public section
`Lease` or the interrupt requests of a guest. -/
abbrev afterFetch (newer older : List Prefetched) : Memory π :=
abbrev dropRewritten : Memory π :=
abbrev MemorySystem (π : Type) (State : Type) := Lts (Agent π × Option MemEvent) State
atomic read-modify-write. A processor may also copy code early, and run the copies later. -/
def addPrefetched (a : PAddr) : Memory π :=
def Agent.isProcessor : Agent π → Bool
def avoids (loc : Loc) : Bool := !(m.pending i).any (overlap loc ·.loc)
def BufferEntry.bytes : BufferEntry → Bytes
def BufferEntry.isFence (m : BufferedFence) : BufferEntry → Bool
def BufferEntry.isWrite (kind : StoreKind) : BufferEntry → Bool
def BufferEntry.passes (p : Profile) (young old : BufferEntry) : Bool :=
def BufferEntry.snooped (e : BufferEntry) : Bool := !e.isWrite .nonTemporal
def BufferEntry.unordered (p : Profile) : BufferEntry → BufferEntry → Bool
def canLoad (loc : Loc) : Bool :=
def canRmw (loc : Loc) : RmwKind → Bool
def canWalkUpdate (loc : Loc) : Bool :=
def codeView : Contents :=
def DeviceAccess.event : DeviceAccess → MemEvent
def drained : Bool := (m.buffer.get i).isEmpty
def enqueue (e : BufferEntry) : Memory π := m.setBuffer i (m.buffer.get i ++ [e])
def fenced : Bool := (m.buffer.get i).any (BufferEntry.isFence .mfence)
def fetched (loc : Loc) : Option (List Byte) :=
def forwardsWhole (stores : List Bytes) (loc : Loc) : Bool :=
def land (noticed : Bool) (bytes : Bytes) : Memory π :=
def markMissed (bytes : Bytes) : Table (Agent π) (List Prefetched) :=
def Memory.initial (contents : Contents) : Memory π :=
def noteWrites (kind : StoreKind) (loc : Loc) : Memory π :=
def overwrite (bytes : Bytes) : Memory π := { m with contents := m.contents.write bytes }
def pending : List Bytes := (m.buffer.get i).map BufferEntry.bytes
def Prefetched.bytes (x : Prefetched) : Bytes := (x.addr, x.val) :: x.below
def Prefetched.miss (x : Prefetched) (loc : Loc) : Prefetched :=
def Prefetched.note (x : Prefetched) (kind : StoreKind) (loc : Loc) : Prefetched :=
def RmwKind.noticed (changes : List ByteUpdate) : RmwKind → Loc
def setBuffer (q : List BufferEntry) : Memory π := { m with buffer := m.buffer.set i q }
def setPrefetched (copies : List Prefetched) : Memory π :=
def skipChoice (faults : Bool) : Choice := if faults then .faultSkipsBuffer else .walkSkipsBuffer
def stale (a : PAddr) : List Prefetched :=
def unsettled (loc : Loc) : Bool :=
def view : Contents := .ofFn fun a => (m.pending i).foldl (byteAfter a) (m.contents.get a)
def x86Memory (p : Profile) : MemorySystem π (Memory π)
end Memory
end Memory
end X86
inductive Agent (π : Type)
inductive BufferedFence
inductive BufferEntry
inductive DeviceAccess
inductive Fence
inductive Internal : Memory π → Prop
inductive MemEvent
inductive RmwKind
inductive Serve : MemEvent → Memory π → Prop
inductive StoreKind
instance {π : Type} : Hashable (Agent π) := ⟨fun _ => 0⟩
module
namespace Memory
namespace Memory
namespace X86
public import X86.Base.Address
public import X86.Base.Lts
public import X86.Config.Profile
reaches memory in a later internal step. A load reads through its agent's buffer. An `rmw` is an
SDM 1 10.4.6.2, 3A 11.1.3. -/
structure Memory (π : Type) where
structure Prefetched where
the memory of a machine must serve every kind of event. -/
variable (p : Profile) (m : Memory π) (i : Agent π)
variable (p : Profile) (m : Memory π) (i : Agent π)
variable {π : Type} [DecidableEq π]
