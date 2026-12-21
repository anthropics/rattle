-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
module

public import X86.Machine.Request
public import X86.Machine.Mmu

/-! A processor may run later instructions while an access waits for its page walk. That shows
only if an entry on the path changes meanwhile. Here the processor watches one such entry and
reads bytes ahead; once the entry has changed, fetches and loads may take those bytes in order.
So loads keep their order, except that they may miss flags that walks set during the watch. -/

@[expose] public section
namespace X86

/-- Bytes read before the request for them. -/
structure EarlyRead where
  /-- `none` for a structure that controls a guest, whose address `la` is physical. -/
  walks : Option WalkPair
  la : Bits 64
  /-- They have passed a user access, so they may no longer serve a supervisor access, unless it is
  `implicit`. -/
  user : Bool
  /-- The present instruction has translated an access that they may serve. -/
  claimed : Bool
  /-- They were fetched, not loaded. -/
  code : Bool
  bytes : Bytes

/-- One watched page entry, and what was read while watching it. -/
structure ReadAhead where
  /-- The address of the watched entry. -/
  entry : PAddr
  /-- The values seen in it. -/
  (first last : PageEntry)
  /-- The bytes in which walks have since set flags, newest first. -/
  marked : List ByteUpdate
  /-- Oldest first. -/
  reads : List EarlyRead

/-- The access is in the same page and could use the same walks. If it also stores, the bytes start
within its first 16 bytes. If it is a fetch, they start in the same aligned 8 bytes. -/
def EarlyRead.serves (x : EarlyRead) (r : Paging) (la : Bits 64) (acc : Access) : Bool :=
  x.la >>> 12 == la >>> 12 && x.walks.any (·.permits r acc)
    && (acc.isUser || acc.privilege == .implicit || !x.user)
    && (!acc.stores || Bits.ult (x.la - la) 16#64) && (!acc.isFetch || x.la >>> 3 == la >>> 3)

def EarlyRead.claim (x : EarlyRead) (r : Paging) (la : Bits 64) (acc : Access) : EarlyRead :=
  { x with
    user := x.user || acc.isUser, claimed := (x.claimed && !acc.isFetch) || x.serves r la acc }

def EarlyRead.claimControl (x : EarlyRead) (a : PAddr) : EarlyRead :=
  { x with claimed := x.claimed || (x.walks.isNone && x.la.toNat == a) }

def EarlyRead.forward (x : EarlyRead) (stored : Bytes) : EarlyRead :=
  { x with bytes := x.bytes.map fun y => (y.1, byteAfter y.1 y.2 stored) }

def Bytes.from (a : PAddr) (values : List Byte) : Bytes := (List.range' a values.length).zip values

/-- A byte that still holds what a walk wrote goes back to what the walk found. -/
def Bytes.unmark (bytes : Bytes) (missed : List ByteUpdate) : Bytes :=
  bytes.map fun y =>
    (y.1, (missed.filter (·.addr == y.1)).foldl (fun b z => if b == z.new then z.old else b) y.2)

def Bytes.read (bytes : Bytes) : (code : Bool) → MemEvent
  | true => .fetch (Bytes.loc bytes.reverse) (some (bytes.reverse.map (·.2)))
  | false => .load bytes

/-- Where bytes at `la` may be read. -/
def Mmu.sources (m : Mmu) (isRam : PAddr → Bool) (r : Paging) (la : Bits 64) :
    List (Option WalkPair × PAddr) :=
  (m.targets isRam r la).map (fun x => (some x.1, x.2))
    ++ if r.inGuest && isRam la.toNat then [(none, la.toNat)] else []

namespace ReadAhead

/-- Look at the watched entry again, or start to watch another. -/
def see (entry : PAddr) (value : PageEntry) (old : Option ReadAhead) : ReadAhead :=
  match old.filter (·.entry == entry) with
  | some x => { x with last := value }
  | none => { entry := entry, first := value, last := value, marked := [], reads := [] }
