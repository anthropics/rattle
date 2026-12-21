

























            bytes := .from a values } missed)
          { walks := w, la := la, user := false, claimed := false, code := code
        (see a (e.trim level) old)
        (x.push
      (inPage : !values.isEmpty && la.toNat % pageBytes + values.length ≤ᵇ pageBytes) :
      (missed : Nat) (code : Bool) (watching : old = some x)
      (next : (a, level) ∈ m.entries cpu r waiting acc) :
      (target : (w, a) ∈ m.sources isRam r la)
      (watching : old = some x) (fill : m.Fill p cpu r e m') :
      (watching : old = some x) (marked : m.SetDirty p cpu r (.linear waiting acc) true e m') :
      Step ((Bytes.from a values).read code) m
      Step (Tlb.read (faults := false) (List.range' a level.entryBytes) e) m
      Step e m' (x.note e)
      Step e m' (x.note e)
    && (!acc.stores || Bits.ult (x.la - la) 16#64) && (!acc.isFetch || x.la >>> 3 == la >>> 3)
    && (acc.isUser || acc.privilege == .implicit || !x.user)
    (acc : Access) (m : Mmu) (old : Option ReadAhead) in
    (some bytes.reverse, .fetch loc (some bytes.reverse))
    (v, .load (loc.place v))
    (y.1, (missed.filter (·.addr == y.1)).foldl (fun b z => if b == z.new then z.old else b) y.2)
    (·.bytes.map (·.2))
    ++ if r.inGuest && isRam la.toNat then [(none, la.toNat)] else []
    if marks then none else some { x with reads := x.reads.map (·.claim r la acc) }
    let v := Bits.ofBytes (8 * loc.length) bytes
    List (Option WalkPair × PAddr) :=
    user := x.user || acc.isUser, claimed := (x.claimed && !acc.isFetch) || x.serves r la acc }
  (first last : PageEntry)
  (m.targets isRam r la).map (fun x => (some x.1, x.2))
  (x.reads[0]?.filter fun y => x.changed && y.claimed && y.code == code && y.bytes.loc == loc).map
  /-- `none` for a structure that controls a guest, whose address `la` is physical. -/
  /-- Look at an entry on the path of the waiting access. -/
  /-- Oldest first. -/
  /-- Set a dirty flag in the second table for the waiting access. -/
  /-- The address of the watched entry. -/
  /-- The bytes in which walks have since set flags, newest first. -/
  /-- The present instruction has translated an access that they may serve. -/
  /-- The values seen in it. -/
  /-- They have passed a user access, so they may no longer serve a supervisor access, unless it is
  /-- They were fetched, not loaded. -/
  /-- Walk for any address. -/
  `implicit`. -/
  bytes : Bytes
  bytes.map fun y =>
  claimed : Bool
  code : Bool
  entry : PAddr
  la : Bits 64
  marked : List ByteUpdate
  match old.filter (·.entry == entry) with
  reads : List EarlyRead
  user : Bool
  walks : Option WalkPair
  x.la >>> 12 == la >>> 12 && x.walks.any (·.permits r acc)
  { x with
  { x with bytes := x.bytes.map fun y => (y.1, byteAfter y.1 y.2 stored) }
  { x with claimed := x.claimed || (x.walks.isNone && x.la.toNat == a) }
  { x with marked := x.marked.filter (!loc.contains ·.addr) }
  { x with reads := x.reads ++ [{ y with bytes := y.bytes.unmark (x.marked.take missed) }] }
  | .any _ | .choice _ | .persist _ | .fence .lfence | .fence .discardPrefetch
  | .fence (.buffered .sfence) | .fence (.buffered .endString) => some x
  | .fence .discardRewritten => some x
  | .fetch loc => (x.oldest (code := true) loc.reverse).map fun bytes =>
  | .load (_ :: _) => some x.unread
  | .load loc => (x.oldest (code := false) loc).map fun bytes =>
  | .platform (.readMsr _) | .platform (.writeMsr _ _) | .changeTlb _ | .virt _ => some x
  | .platform .clock | .platform .random | .platform (.invlpgb _) => some x
  | .readApic | .writeApic _ | .platform (.ipi _) | .platform (.eoi _) => some x
  | .rmw .lock loc _ => some (x.wrote loc).unread
  | .store _ bytes => some { x.wrote bytes.loc with reads := x.reads.map (·.forward bytes) }
  | .translate la acc =>
  | .virt (.isRam a) => some { x with reads := x.reads.map (·.claimControl a) }
  | .walkUpdate changes => { x with marked := changes.filter (fun y => y.new != y.old) ++ x.marked }
  | _ => none
  | _ => none
  | _ => x
  | dirty (x : ReadAhead) (e : MemEvent) (m' : Mmu)
  | false => .load bytes
  | fill (x : ReadAhead) (e : MemEvent) (m' : Mmu)
  | none => { entry := entry, first := value, last := value, marked := [], reads := [] }
  | read (x : ReadAhead) (w : Option WalkPair) (la : Bits 64) (a : PAddr) (values : List Byte)
  | some x => { x with last := value }
  | true => .fetch (Bytes.loc bytes.reverse) (some (bytes.reverse.map (·.2)))
  | watch (a : PAddr) (level : PageLevel) (e : PageEntry)
-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-! A processor may run later instructions while an access waits for its page walk. That shows
/-- A byte that still holds what a walk wrote goes back to what the walk found. -/
/-- Add a read, which misses the newest `missed` marks. -/
/-- Bytes read before the request for them. -/
/-- Drop what was read. Flags may still be missed. -/
/-- Forget the marks in bytes that the processor overwrites. -/
/-- Look at the watched entry again, or start to watch another. -/
/-- Note the flags that a walk sets. -/
/-- One watched page entry, and what was read while watching it. -/
/-- Steps taken while an access to `waiting` has no translation yet. -/
/-- The access is in the same page and could use the same walks. If it also stores, the bytes start
/-- The answer, and the access that it replaces. A fetch lists its last byte first. -/
/-- The oldest bytes, if they may serve `loc`. -/
/-- What is left after an ordinary answer to a request. Nothing is left after a request that is not
/-- Where bytes at `la` may be read. -/
@[expose] public section
abbrev unread (x : ReadAhead) : ReadAhead := { x with reads := [] }
abbrev wrote (x : ReadAhead) (loc : Loc) : ReadAhead :=
def after (x : ReadAhead) (r : Paging) (marks : Bool) : Req → Option ReadAhead
def answer (x : ReadAhead) : (q : Req) → Option (q.Ans × MemEvent)
def Bytes.from (a : PAddr) (values : List Byte) : Bytes := (List.range' a values.length).zip values
def Bytes.read (bytes : Bytes) : (code : Bool) → MemEvent
def Bytes.unmark (bytes : Bytes) (missed : List ByteUpdate) : Bytes :=
def changed (x : ReadAhead) : Bool := x.first != x.last
def EarlyRead.claim (x : EarlyRead) (r : Paging) (la : Bits 64) (acc : Access) : EarlyRead :=
def EarlyRead.claimControl (x : EarlyRead) (a : PAddr) : EarlyRead :=
def EarlyRead.forward (x : EarlyRead) (stored : Bytes) : EarlyRead :=
def EarlyRead.serves (x : EarlyRead) (r : Paging) (la : Bits 64) (acc : Access) : Bool :=
def Mmu.sources (m : Mmu) (isRam : PAddr → Bool) (r : Paging) (la : Bits 64) :
def note (x : ReadAhead) : MemEvent → ReadAhead
def oldest (x : ReadAhead) (code : Bool) (loc : Loc) : Option (List Byte) :=
def pop (x : ReadAhead) : ReadAhead := { x with reads := x.reads.drop 1 }
def push (x : ReadAhead) (y : EarlyRead) (missed : Nat) : ReadAhead :=
def see (entry : PAddr) (value : PageEntry) (old : Option ReadAhead) : ReadAhead :=
end ReadAhead
end X86
inductive Step : MemEvent → Mmu → ReadAhead → Prop
listed, such as an empty load, or a translation that `marks` its page dirty. -/
module
namespace ReadAhead
namespace X86
only if an entry on the path changes meanwhile. Here the processor watches one such entry and
public import X86.Machine.Mmu
public import X86.Machine.Request
reads bytes ahead; once the entry has changed, fetches and loads may take those bytes in order.
So loads keep their order, except that they may miss flags that walks set during the watch. -/
structure EarlyRead where
structure ReadAhead where
variable (p : Profile) (cpu : CpuModel) (isRam : PAddr → Bool) (r : Paging) (waiting : Bits 64)
within its first 16 bytes. If it is a fetch, they start in the same aligned 8 bytes. -/
