






















        { s with mem := fun x => if x == a then v else s.mem x, buffer := s.buffer.set i rest }
      (newest : (s.buffer.get i).reverse.lookup a = some v) : Step s i (some (.read a v)) s
      (oldest : s.buffer.get i = (a, v) :: rest) :
      (unbuffered : (s.buffer.get i).lookup a = none) : Step s i (some (.read a (s.mem a))) s
      Step s i (some (.write a v)) { s with buffer := s.buffer.set i (s.buffer.get i ++ [(a, v)]) }
      Step s i (some .unlock) { s with owner := none }
      Step s i none
    Prop :=
    Prop :=
    t.mem = final ∧
    ∀ i, t.buffer.get i = [] ∧ eventsOf i h = (accesses i).flatMap CellAccess.toTso
  (contents.read (8 * (cells.loc a).length) (cells.loc a)).toNat
  /-- Oldest write first. -/
  buffer : Table (Agent π) (List (Nat × Nat))
  mem : Nat → Nat
  owner : Option (Agent π)
  | .drain => .fence .drain
  | .fence (.buffered .sfence) | .fence (.buffered .endString) | .fence .lfence => true
  | .fence => .fence (.buffered .mfence)
  | .fence | .drain => [.fence]
  | .load _ | .store _ _ | .rmw _ _ | .fence _ | .fetch _ _ | .prefetch _
  | .read a v => .load ((cells.loc a).place v)
  | .read a v => [.read a v.toNat]
  | .rmw a old new => .rmw .lock ((cells.loc a).change old new)
  | .rmw a old new => [.lock, .read a old.toNat, .write a new.toNat, .unlock]
  | .store .nonTemporal [] | .store .string [] => true
  | .walkRead _ _ | .walkUpdate _ => false
  | .write a v => .store .plain ((cells.loc a).place v)
  | .write a v => [.write a v.toNat]
  | [] => true
  | a :: rest => !rest.contains a && distinct rest
  | drain
  | fence
  | fence
  | fence (empty : s.buffer.get i = []) : Step s i (some .fence) s
  | lock
  | lock (free : s.owner = none) : Step s i (some .lock) { s with owner := some i }
  | propagate {a v : Nat} {rest : List (Nat × Nat)} (free : s.unblocked i)
  | read (a : Nat) (v : (cells.loc a).Value)
  | read (a v : Nat)
  | readBuffer {a v : Nat} (free : s.unblocked i)
  | readMemory {a : Nat} (free : s.unblocked i)
  | rmw (a : Nat) (old new : (cells.loc a).Value)
  | s, (i, e) => s.Step i e
  | unlock
  | unlock (held : s.owner = some i) (empty : s.buffer.get i = []) :
  | write (a : Nat) (v : (cells.loc a).Value)
  | write (a v : Nat)
  | write {a v : Nat} :
  ∀ i, (eventsOf i h).filter (!·.idle) = (accesses i).map CellAccess.toMemory
  ∃ h t, Tso.lts.Trace { mem := initial, buffer := Table.const [], owner := none } h t ∧
-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-! The x86-TSO storage machine as Sewell et al. give it (CACM 2010), and the accesses it covers.
/-- A plain or locked access to one whole cell, or a fence. -/
/-- Each agent's events in `h` but the `idle` ones, with values read, are those in `accesses`. -/
/-- Locations past the end have no bytes and hold 0. -/
/-- No byte appears twice. -/
/-- The bytes of each location. Sizes may differ. -/
/-- The machine can make these accesses, taking memory from `initial` to `final`. -/
/-- The weaker fences, and weaker stores of no bytes, which this machine lacks. -/
@[expose] public section
abbrev Cells := List Loc
abbrev Cells.loc (cells : Cells) (a : Nat) : Loc := cells.getD a []
def CellAccess.toMemory : CellAccess cells → MemEvent
def CellAccess.toTso : CellAccess cells → List TsoEvent
def Cells.disjoint (cells : Cells) : Bool := distinct cells.flatten
def Cells.values (cells : Cells) (contents : Contents) (a : Nat) : Nat :=
def distinct : Loc → Bool
def lts : Lts (Agent π × Option TsoEvent) (Tso π)
def MemEvent.idle : MemEvent → Bool
def Performs (h : List (Agent π × MemEvent)) (accesses : Agent π → List (CellAccess cells)) :
def TsoAllows (initial final : Nat → Nat) (accesses : Agent π → List (CellAccess cells)) :
def unblocked (s : Tso π) (i : Agent π) : Bool := s.owner.all (· == i)
end Tso
end X86
inductive CellAccess (cells : Cells)
inductive Step (s : Tso π) (i : Agent π) : Option TsoEvent → Tso π → Prop
inductive TsoEvent
Its locations are numbered; `Cells` says which bytes of memory make up each. -/
module
namespace Tso
namespace X86
public import X86.Theory.Ex86
structure Tso (π : Type) where
variable {cells : Cells}
variable {π : Type} [DecidableEq π]
