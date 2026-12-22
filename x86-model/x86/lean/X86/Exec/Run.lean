




































           .processor i (.guestWalk e (.guest (.setAccessed y.2 la) 0)) 0,
           .propagate (.processor i) 0,
           else .processor i (.guestWalk e (.guest (.extend y.2 la) 0)) 0])
           if (y.1.next (cfg.cpu i) c.regs.paging la e).unmarked c.regs.paging acc
           lookUp i e (.placed (.fault y.2) 0),
           then lookUp i e (.markRefused y.2 1)
          [.processor i (.guestSetDirty e (.guest (.setDirty y.2) 0)) 0,
          let e := entry (s.mem.view (.processor i)) a
        ((served s i x.1.target).toList.flatMap fun a =>
        ++ resolveOn s i x.1.target x.2
        tendGuest s i ++ [.processor i (.execute (oracle 0 false)) 0]
       .processor i (.guestSetDirty e (.nested j (.mark y.2))) 0,
       .processor i (.guestWalk e (.extend y.2 x.address)) 0]
       .processor i (.guestWalk e (.setAccessed y.2 x.address)) 0,
      (needs.filter (·.1.target.address == y.1.entryAddress table la)).flatMap fun x =>
      (Tlb.consult cfg.profile (cfg.cpu i) cfg.isRam c.regs.paging la acc c.tlb x.1).isSome
      (w.serves x).map (w.target · x.address)
      ++ progress cfg s i pick.value
      [lookUp i e (.nested j (.fault y.2)), .propagate (.processor i) 0,
      Arrival.all.map fun x => interrupt i (.diverted x)
      else []
      let e := entry (s.mem.view (.processor i)) ((y.1.entry table x.address).headD 0)
      makeRoom s i ++ shootdownSometimes s i value ++ (events cfg s i value).map (interrupt i) ++
      w.result.page?.isSome && !w.unmarked c.regs.paging x.2
     .processor i (.walk e (.setAccessed x.1 la)) 0, .processor i (.walk e (.extend x.1 la)) 0]
    ((c.guestTlb.walks c.regs.paging).lookup c.regs.paging x.1).any fun w =>
    (c.guestTlb.lookup c.regs.paging x.address).findSome? fun w =>
    (fuel : Nat) → X86Machine n → X86Machine n
    (lowest (·.1.shift) tables).flatMap fun y => y.1.result.table?.toList.flatMap fun table =>
    (pick.background.bind fun k => oneOf (background s i pick.value) k).toList
    (x.1, x.2, x.1.entryAddress table la)
    ++ (lowest (·.1.shift) tables).flatMap fun y => y.1.result.table?.toList.flatMap fun table =>
    ++ [.processor i (.evict 16) 0]
    ++ if (s.mem.prefetched.get (.processor i)).length <ᵇ 64 then [.processor i (.prefetch value) 0]
    ++ leaseUses s i value
    ++ q.linear?.toList.flatMap fun x => guestWalkOn cfg s i needs x.1 x.2
    ++ walks s i (s.mem.view (.processor i)) la ++ walks s i s.mem.contents la
    [.processor i (.evictLinear 16) 0, .processor i (.evictNested 32) 0] ++
    [.processor i (.lease (.load now)) 0, .processor i (.lease (.rmw .implicit [change])) 0]
    [.processor i (.walk e (.extend x.2.1 la)) 0, .processor i (.walk e (.setAccessed x.2.1 la)) 0]
    [if value % 2 == 0 then .tick i else chooseTimer s i value]
    [lookUp i e (.setDirty x.1), lookUp i e (.fault x.1), .propagate (.processor i) 0,
    if c.regs.virt.inGuest then guestLookUp cfg s i (.linear la acc) else
    if s.outcome != .running then s else
    let a := x.start + value / 256 % x.size
    let c := s.processors.get i
    let change : ByteUpdate := ⟨a, s.mem.contents.get a, Bits.ofNat 8 value⟩
    let e := entry (s.mem.view (.processor i)) x.2
    let e := entry memory x.2.2
    let now := x.seen.loc.map fun a => (a, (s.mem.view (.processor i)).get a)
    let usable := (c.tlb.lookup c.regs.paging la).zipIdx.filter fun x =>
    let x := (rest.foldl deeper first).2
    List (Action n) :=
    lookup := .noWalk }
    match (s.processors.get i).status with
    match (schedule step s).findSome? (next isa cfg s) with
    match oneOf usable value with
    y.1.permissions.accessed && y.1.result.table?.isSome && y.1.settled.isEmpty
    | .running _ (.ask q _) => respond cfg s i value q
    | _ =>
    | none => lookUp i 0#64 .noWalk :: walkOn s i la
    | none => s
    | some x => [lookUp i 0#64 (.cached x.2)]
    | some y => run schedule (step + 1) fuel y.2
   .processor i (.evict (value % (s.processors.get i).tlb.length)) 0,
   .processor i (.execute (oracle 0 false)) 0,
   .repeatStore (.processor i) slot,
   .tick i, chooseTimer s i value] ++ receives s i ++ shootdowns s i (value % 2 == 1)
  (c.tlb.lookup c.regs.paging la).zipIdx.filterMap fun x => x.1.result.table?.map fun table =>
  (if 16 <ᵇ (s.mem.buffer.get (.processor i)).length then [.propagate (.processor i) 0] else [])
  (needs.filter (·.1.final && marked)).flatMap (fun x => resolveOn s i x.1.target x.2)
  (oneOf (s.processors.get i).leases value).toList.flatMap fun x =>
  (oneOf (tables s i la) la.toNat).toList.flatMap fun x =>
  (s.platform.inFlight.zipIdx.filter (·.1.1 == i)).map fun x => .processor i (.receive x.1.2) x.2
  (s.platform.shootdowns.zipIdx.filter (·.1.target == i)).map fun x => .shootdown x.2 keepCode
  .processor i (.execute { oracle 0 false with entry := e, lookup := choice }) 0
  .timer i (if running && value % 4 <ᵇ 2 then .preemption else .apic)
  /-- Answers `any`, `choice`, `random` and port input, and aims other actions. -/
  /-- Try this background action first. -/
  [.init, .sipi, .nmi, .extInt] ++ rivals.map .earlier ++ [.vector, .user]
  [.propagate (.processor i) 0, .propagate (.processor i) slot,
  background : Option Nat
  else shootdowns s i false ++ [.propagate (.processor i) 0]
  held.map (fun y => lookUp i 0#64 (.placed (.cached y.2) 0)) ++
  if !(s.processors.get i).regs.virt.inGuest then [] else
  if c.regs.paging.nested.isNone then some x.address else
  if value % 4 != 0 || (shootdowns s i false).isEmpty then []
  if y.1.shift <ᵇ x.1.shift then y else x
  let c := s.processors.get i
  let c := s.processors.get i
  let c := s.processors.get i
  let c := s.processors.get i
  let c := s.processors.get i
  let held := ((c.guestTlb.walks c.regs.paging).lookup c.regs.paging la).zipIdx
  let held := (c.guestTlb.lookup c.regs.paging x.address).zipIdx
  let la := Bits.ofNat 64 value
  let marked := !c.regs.paging.cr0.pg || q.linear?.all fun x =>
  let needs := (c.guestTlb.nestedAccesses (cfg.cpu i) c.regs.paging q).zipIdx
  let pick := picks step
  let rivals := if cfg.profile.allows .earlierVectorFirst then [rival s i value] else []
  let running := (s.processors.get i).apic.preemptionTimer != .stopped
  let slot := value % (s.mem.buffer.get (.processor i)).length
  let tables := held.filter fun y =>
  let tables := held.filter fun y => y.1.permissions.accessed && y.1.result.table?.isSome
  let work : List (Action n) :=
  lookUp i 0#64 (.nested j .noWalk) :: held.map (fun y => lookUp i 0#64 (.nested j (.cached y.2)))
  match (tables s i la).filter (·.1.permissions.accessed) with
  match oneOf (List.finRange n) pick.processor with
  priorityClass ((s.processors.get i).apic.deliverable.getD 0#8) ++ Bits.ofNat 4 value
  processor : Nat
  value : Nat
  work ++ .propagate (.processor i) 0 :: receives s i ++
  xs.filter fun x => xs.all fun y => shift x ≤ᵇ shift y
  { number := number, flag := flag, code := none, register := none, entry := 0#64
  | .any bound => [.processor i (.execute (oracle (value % (bound + 1)) false)) 0]
  | .choice d => [.processor i (.execute (oracle 0 ((cfg.profile d).pick (value % 2 == 1)))) 0]
  | .platform .random => [.processor i (.execute { oracle 0 false with register := draw value }) 0]
  | .succ fuel, s =>
  | .translate la acc =>
  | .translatePhysical a kind => guestLookUp cfg s i (.physical a kind)
  | .zero, s => s
  | [] => []
  | first :: rest =>
  | none => []
  | q => [.processor i (.execute (complete cfg s i (oracle value false) q)) 0]
  | some i =>
-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-! Running a machine. A schedule proposes actions, best first, and the first legal one is taken.
/-- A page that may stay clean is marked first. -/
/-- An odd `value` draws `value / 2`; an even one finds no random number ready. -/
/-- Answer need `j` of a guest, or continue in the second table. -/
/-- Continue from the lowest table reached through marked entries. -/
/-- Keep the buffer and the held walks to about 16 entries. -/
/-- Look at one lease, or write a byte of it. -/
/-- Move processor `i` forward, or else its buffer, its messages or its clock. -/
/-- One time in four take a shootdown, or drain a store that holds it up. -/
/-- Some vector in the class of the highest request. -/
/-- Steps around processor `i` that may come before its `progress`. At most 64 bytes are
/-- Take up to `fuel` steps, numbered from `step`. Stop early at a final outcome, or if no proposed
/-- The events to try, most urgent first. -/
/-- The held tables for `la`, by position, each with the address of its entry. -/
/-- What only a guest needs between instructions. -/
/-- What the scheduler decides in one step. -/
/-- Where a guest's table entry is, if a held walk says so. -/
@[expose] public section
`logFull`, guest walks that no access waits for, skipped or split shootdowns, lost startup signals
`scheduleBy` turns a stream of `Pick`s into a schedule. It leaves out devices, `readAhead`, early
abbrev Schedule (n : Nat) := (step : Nat) → X86Machine n → List (Action n)
action is legal. -/
and ignored INITs. -/
def background (value : Nat) : List (Action n) :=
def chooseTimer (value : Nat) : Action n :=
def deeper (x y : Walk × Nat × PAddr) : Walk × Nat × PAddr :=
def draw (value : Nat) : Option (Bits 64) := guardThen (value % 2 == 1) (Bits.ofNat 64 (value / 2))
def entry (memory : Contents) (a : PAddr) : PageEntry := memory.read 64 (List.range' a 8)
def events (value : Nat) : List AcceptOracle :=
def guestLookUp (q : Lookup) : List (Action n) :=
def guestWalkOn (needs : List (NestedAccess × Nat)) (la : Bits 64) (acc : Access) :
def interrupt (a : AcceptOracle) : Action n := .processor i (.interrupt a) 0
def leaseUses (value : Nat) : List (Action n) :=
def lookUp (e : PageEntry) (choice : TranslateOracle) : Action n :=
def lowest {α : Type} (shift : α → Nat) (xs : List α) : List α :=
def makeRoom : List (Action n) :=
def oneOf {α : Type} (xs : List α) (k : Nat) : Option α := xs[k % xs.length]?
def oracle (number : Nat) (flag : Bool) : Oracle :=
def progress (value : Nat) : List (Action n) :=
def receives : List (Action n) :=
def resolveOn (x : GuestAccess) (j : Nat) : List (Action n) :=
def respond (value : Nat) : Req → List (Action n)
def rival (value : Nat) : Bits 8 :=
def run (schedule : Schedule n) (step : Nat) :
def scheduleBy (picks : Nat → Pick) : Schedule n := fun step s =>
def served (x : GuestAccess) : Option PAddr :=
def shootdowns (keepCode : Bool) : List (Action n) :=
def shootdownSometimes (value : Nat) : List (Action n) :=
def tables (la : Bits 64) : List (Walk × Nat × PAddr) :=
def tendGuest : List (Action n) :=
def walkOn (la : Bits 64) : List (Action n) :=
def walks (memory : Contents) (la : Bits 64) : List (Action n) :=
dirty flags, fetches that use or keep prefetched bytes, `outsideRam`, `largeApic`, `wideTable`,
end Interp
end X86
module
namespace Interp
namespace X86
prefetched. -/
public import X86.Exec.Interp
public import X86.Machine.Outcome
structure Pick where
variable (isa : Isa) (cfg : Config n)
variable (s : X86Machine n) (i : Fin n)
variable {n : Nat}
