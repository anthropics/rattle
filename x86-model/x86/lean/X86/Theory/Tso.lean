-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
module

public import X86.Theory.Ex86

/-! The x86-TSO storage machine as Sewell et al. give it (CACM 2010), and the accesses it covers.
Its locations are numbered; `Cells` says which bytes of memory make up each. -/

@[expose] public section
namespace X86
variable {π : Type} [DecidableEq π]

inductive TsoEvent
  | read (a v : Nat)
  | write (a v : Nat)
  | fence
  | lock
  | unlock

structure Tso (π : Type) where
  mem : Nat → Nat
  /-- Oldest write first. -/
  buffer : Table (Agent π) (List (Nat × Nat))
  owner : Option (Agent π)

namespace Tso

def unblocked (s : Tso π) (i : Agent π) : Bool := s.owner.all (· == i)

inductive Step (s : Tso π) (i : Agent π) : Option TsoEvent → Tso π → Prop
  | readMemory {a : Nat} (free : s.unblocked i)
      (unbuffered : (s.buffer.get i).lookup a = none) : Step s i (some (.read a (s.mem a))) s
  | readBuffer {a v : Nat} (free : s.unblocked i)
      (newest : (s.buffer.get i).reverse.lookup a = some v) : Step s i (some (.read a v)) s
  | write {a v : Nat} :
      Step s i (some (.write a v)) { s with buffer := s.buffer.set i (s.buffer.get i ++ [(a, v)]) }
  | propagate {a v : Nat} {rest : List (Nat × Nat)} (free : s.unblocked i)
      (oldest : s.buffer.get i = (a, v) :: rest) :
      Step s i none
        { s with mem := fun x => if x == a then v else s.mem x, buffer := s.buffer.set i rest }
  | fence (empty : s.buffer.get i = []) : Step s i (some .fence) s
  | lock (free : s.owner = none) : Step s i (some .lock) { s with owner := some i }
  | unlock (held : s.owner = some i) (empty : s.buffer.get i = []) :
      Step s i (some .unlock) { s with owner := none }

def lts : Lts (Agent π × Option TsoEvent) (Tso π)
  | s, (i, e) => s.Step i e

end Tso

/-- The bytes of each location. Sizes may differ. -/
abbrev Cells := List Loc

def distinct : Loc → Bool
