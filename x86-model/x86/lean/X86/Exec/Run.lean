-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
module

public import X86.Machine.Outcome
public import X86.Exec.Interp

/-! Running a machine. A schedule proposes actions, best first, and the first legal one is taken.
`scheduleBy` turns a stream of `Pick`s into a schedule. It leaves out devices, `readAhead`, early
dirty flags, fetches that use or keep prefetched bytes, `outsideRam`, `largeApic`, `wideTable`,
`logFull`, guest walks that no access waits for, skipped or split shootdowns, lost startup signals
and ignored INITs. -/

@[expose] public section
namespace X86
variable {n : Nat}

abbrev Schedule (n : Nat) := (step : Nat) → X86Machine n → List (Action n)

/-- What the scheduler decides in one step. -/
structure Pick where
  processor : Nat
  /-- Try this background action first. -/
  background : Option Nat
  /-- Answers `any`, `choice`, `random` and port input, and aims other actions. -/
  value : Nat

namespace Interp
variable (isa : Isa) (cfg : Config n)

/-- Take up to `fuel` steps, numbered from `step`. Stop early at a final outcome, or if no proposed
action is legal. -/
def run (schedule : Schedule n) (step : Nat) :
    (fuel : Nat) → X86Machine n → X86Machine n
  | .zero, s => s
  | .succ fuel, s =>
    if s.outcome != .running then s else
    match (schedule step s).findSome? (next isa cfg s) with
    | some y => run schedule (step + 1) fuel y.2
    | none => s

variable (s : X86Machine n) (i : Fin n)

def oracle (number : Nat) (flag : Bool) : Oracle :=
  { number := number, flag := flag, code := none, register := none, entry := 0#64
    lookup := .noWalk }

def lookUp (e : PageEntry) (choice : TranslateOracle) : Action n :=
  .processor i (.execute { oracle 0 false with entry := e, lookup := choice }) 0

/-- The held tables for `la`, by position, each with the address of its entry. -/
def tables (la : Bits 64) : List (Walk × Nat × PAddr) :=
  let c := s.processors.get i
  (c.tlb.lookup c.regs.paging la).zipIdx.filterMap fun x => x.1.result.table?.map fun table =>
    (x.1, x.2, x.1.entryAddress table la)

def entry (memory : Contents) (a : PAddr) : PageEntry := memory.read 64 (List.range' a 8)

def deeper (x y : Walk × Nat × PAddr) : Walk × Nat × PAddr :=
  if y.1.shift <ᵇ x.1.shift then y else x

/-- Continue from the lowest table reached through marked entries. -/
def walkOn (la : Bits 64) : List (Action n) :=
  match (tables s i la).filter (·.1.permissions.accessed) with
  | [] => []
  | first :: rest =>
    let x := (rest.foldl deeper first).2
    let e := entry (s.mem.view (.processor i)) x.2
    [lookUp i e (.setDirty x.1), lookUp i e (.fault x.1), .propagate (.processor i) 0,
     .processor i (.walk e (.setAccessed x.1 la)) 0, .processor i (.walk e (.extend x.1 la)) 0]

def lowest {α : Type} (shift : α → Nat) (xs : List α) : List α :=
  xs.filter fun x => xs.all fun y => shift x ≤ᵇ shift y

/-- Answer need `j` of a guest, or continue in the second table. -/
def resolveOn (x : GuestAccess) (j : Nat) : List (Action n) :=
  let c := s.processors.get i
  let held := (c.guestTlb.lookup c.regs.paging x.address).zipIdx
  let tables := held.filter fun y =>
    y.1.permissions.accessed && y.1.result.table?.isSome && y.1.settled.isEmpty
  lookUp i 0#64 (.nested j .noWalk) :: held.map (fun y => lookUp i 0#64 (.nested j (.cached y.2)))
    ++ (lowest (·.1.shift) tables).flatMap fun y => y.1.result.table?.toList.flatMap fun table =>
      let e := entry (s.mem.view (.processor i)) ((y.1.entry table x.address).headD 0)
      [lookUp i e (.nested j (.fault y.2)), .propagate (.processor i) 0,
       .processor i (.guestSetDirty e (.nested j (.mark y.2))) 0,
       .processor i (.guestWalk e (.setAccessed y.2 x.address)) 0,
       .processor i (.guestWalk e (.extend y.2 x.address)) 0]

/-- Where a guest's table entry is, if a held walk says so. -/
def served (x : GuestAccess) : Option PAddr :=
  let c := s.processors.get i
  if c.regs.paging.nested.isNone then some x.address else
    (c.guestTlb.lookup c.regs.paging x.address).findSome? fun w =>
      (w.serves x).map (w.target · x.address)

def guestWalkOn (needs : List (NestedAccess × Nat)) (la : Bits 64) (acc : Access) :
    List (Action n) :=
  let c := s.processors.get i
  let held := ((c.guestTlb.walks c.regs.paging).lookup c.regs.paging la).zipIdx
  let tables := held.filter fun y => y.1.permissions.accessed && y.1.result.table?.isSome
  held.map (fun y => lookUp i 0#64 (.placed (.cached y.2) 0)) ++
    (lowest (·.1.shift) tables).flatMap fun y => y.1.result.table?.toList.flatMap fun table =>
      (needs.filter (·.1.target.address == y.1.entryAddress table la)).flatMap fun x =>
        ((served s i x.1.target).toList.flatMap fun a =>
          let e := entry (s.mem.view (.processor i)) a
          [.processor i (.guestSetDirty e (.guest (.setDirty y.2) 0)) 0,
           lookUp i e (.placed (.fault y.2) 0),
           .propagate (.processor i) 0,
           .processor i (.guestWalk e (.guest (.setAccessed y.2 la) 0)) 0,
           if (y.1.next (cfg.cpu i) c.regs.paging la e).unmarked c.regs.paging acc
           then lookUp i e (.markRefused y.2 1)
           else .processor i (.guestWalk e (.guest (.extend y.2 la) 0)) 0])
        ++ resolveOn s i x.1.target x.2

/-- A page that may stay clean is marked first. -/
