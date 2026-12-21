-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import X86Run.Run.Engine.State

/-! Quick answers to the kernel's looks at memory, away from bytes that are pinned for writing. -/
namespace X86.User.Runner
open Linux
variable {κ : Type} (s : RunState κ) (i : Nat)

/-- The lowest and highest frame of each buffer that is pinned for writing. -/
def Split.spans : List (Nat × Nat) :=
  s.threads.pinning.flatMap fun t => (t.pinned.filter (·.buffer.kind == .write)).map fun p =>
    (p.loc.min?.getD 0 / pageBytes, p.loc.max?.getD 0 / pageBytes)

def outside (spans : List (Nat × Nat)) (frame : Nat) : Bool :=
  spans.all fun y => frame < y.1 || y.2 < frame

theorem unpinned {a : Nat} (free : outside s.spans (a / pageBytes)) :
    a ∉ s.dense.pinnedForWrite := fun pinned => by
  obtain ⟨j, listed, pinned⟩ := List.mem_flatMap.1 pinned
  obtain ⟨p, held, inside⟩ := List.mem_flatMap.1 pinned
  have := List.all_eq_true.1 free _ (List.mem_flatMap.2 ⟨j, listed, List.mem_map_of_mem held⟩)
  have := Nat.div_le_div_right (c := pageBytes) (List.min?_getD_le_of_mem (k := 0) inside)
  have := Nat.div_le_div_right (c := pageBytes) (List.le_max?_getD_of_mem (k := 0) inside)
  grind

def Split.nonzero (spans : Thunk (List (Nat × Nat))) (frame : Nat) : Bool :=
  if !outside spans.get frame || !(s.queue.get (.processor i)).isEmpty then
    s.dense.nonzero i frame
  else if s.ram.blank frame then false
  else Nat.any 4096 fun k _ => (s.ram.byte (frame * 4096 + k)).toBitVec != 0#8

theorem Split.nonzero_eq : s.nonzero i (.mk fun _ => s.spans) = s.machine.nonzero i := by
  funext frame
  refine .trans ?_ (by rw [UserMachine.nonzero, ← s.pinned_machine]; rfl : s.dense.nonzero .. = _)
  unfold Split.nonzero
  split
  · rfl
  next quick =>
    simp only [Bool.or_eq_true, Bool.not_eq_true', not_or, Bool.not_eq_false] at quick
    have none : s.dense.pinnedForWrite.filter (· / pageBytes == frame) = [] :=
      List.filter_eq_nil_iff.2 fun a pinned e => unpinned s (eq_of_beq e ▸ quick.1) pinned
    have view (a) : (s.dense.memView i).get a = (s.ram.byte a).toBitVec := by
      simp [Memory.view, Memory.pending, dense, Split.with, mem, List.isEmpty_iff.1 quick.2,
        Ram.contents]
    have scan : s.dense.nonzero i frame ↔
        ∃ k < 4096, (s.ram.byte (frame * 4096 + k)).toBitVec ≠ 0#8 := by
      simp only [UserMachine.nonzero, none, view]
      simp [pageBytes, List.mem_range']
      exact ⟨fun ⟨⟨_, k, low, e, used⟩, _⟩ => ⟨k, low, e ▸ used⟩,
        fun ⟨k, low, used⟩ => ⟨⟨_, k, low, rfl, used⟩, _, ⟨k, low, rfl⟩, used⟩⟩
