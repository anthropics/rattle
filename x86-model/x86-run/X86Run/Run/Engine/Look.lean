










        fun ⟨k, low, used⟩ => ⟨⟨_, k, low, rfl, used⟩, _, ⟨k, low, rfl⟩, used⟩⟩
        Ram.contents]
        unpinned s (List.all_eq_true.1 free a named) (List.contains_iff_mem.1 pinned)
        ∃ k < 4096, (s.ram.byte (frame * 4096 + k)).toBitVec ≠ 0#8 := by
      exact ⟨fun ⟨⟨_, k, low, e, used⟩, _⟩ => ⟨k, low, e ▸ used⟩,
      List.any_eq_false.2 fun a named pinned =>
      List.filter_eq_nil_iff.2 fun a pinned e => unpinned s (eq_of_beq e ▸ quick.1) pinned
      refine iff_of_false nofun fun ⟨k, low, e⟩ => e (s.ram.blank_zero _ ?_)
      rwa [show (frame * 4096 + k) / 4096 = frame by omega]
      simp [Memory.view, Memory.pending, dense, Split.with, mem, List.isEmpty_iff.1 quick.2,
      simp [pageBytes, List.mem_range']
      simp only [UserMachine.nonzero, none, view]
    (p.loc.min?.getD 0 / pageBytes, p.loc.max?.getD 0 / pageBytes)
    a ∉ s.dense.pinnedForWrite := fun pinned => by
    exact (if_pos (Bool.and_eq_true_iff.2 ⟨granted, congrArg not this⟩)).symm
    have : overlap (y.loc K x) y.pinnedForWrite = false :=
    have none : s.dense.pinnedForWrite.filter (· / pageBytes == frame) = [] :=
    have scan : s.dense.nonzero i frame ↔
    have view (a) : (s.dense.memView i).get a = (s.ram.byte a).toBitVec := by
    let y := f (s.nonzero i (.mk fun _ => s.spans)) (s.seen K i)
    next => generalize 4096 = size; simp [Nat.any_eq_finRange_any, Fin.exists_iff]
    next blank =>
    obtain ⟨granted, free⟩ := Bool.and_eq_true_iff.1 quick
    refine Bool.eq_iff_iff.2 (Iff.trans ?_ scan.symm)
    s.dense.nonzero i frame
    simp only [Bool.or_eq_true, Bool.not_eq_true', not_or, Bool.not_eq_false] at quick
    some ((y.loc K x).map (y.memView i).get)
    some { s.set i (.inKernel pins (k ())) with kernel := y }
    some { s.set i (.inKernel pins (k (s.peek i K x, s.seen K i))) with kernel := s.seen K i }
    split
  else if s.ram.blank frame then false
  else Nat.any 4096 fun k _ => (s.ram.byte (frame * 4096 + k)).toBitVec != 0#8
  else y.peek K i x
  extract_lets y
  funext frame
  grind
  have := List.all_eq_true.1 free _ (List.mem_flatMap.2 ⟨j, listed, List.mem_map_of_mem held⟩)
  have := Nat.div_le_div_right (c := pageBytes) (List.le_max?_getD_of_mem (k := 0) inside)
  have := Nat.div_le_div_right (c := pageBytes) (List.min?_getD_le_of_mem (k := 0) inside)
  have unfenced := Bool.eq_false_iff.2 ‹_›
  if !outside spans.get frame || !(s.queue.get (.processor i)).isEmpty then
  if s.mem.fenced (.processor i) then none else
  if x.accessible (y.reach K) && (y.loc K x).all (outside spans <| · / pageBytes) then
  let spans := s.spans
  let y := s.dense.seenBy K i
  match s.threads.get i with
  next quick =>
  next quick =>
  obtain ⟨j, listed, pinned⟩ := List.mem_flatMap.1 pinned
  obtain ⟨p, held, inside⟩ := List.mem_flatMap.1 pinned
  refine .trans ?_ (by rw [UserMachine.nonzero, ← s.pinned_machine]; rfl : s.dense.nonzero .. = _)
  refine .trans ?_ (congrArg (fun l => ite (_ && !overlap _ l) _ _) s.pinned_machine.symm)
  rw [Split.nonzero_eq] at e
  rw [← Split.get_machine] at e
  s.threads.pinning.flatMap fun t => (t.pinned.filter (·.buffer.kind == .write)).map fun p =>
  simp only [Split.peek_eq] at e
  spans.all fun y => frame < y.1 || y.2 < frame
  split
  split
  split at e <;> cases e <;> simp only [Steps, Split.machine, Split.set, Live.expand_set]
  split at e <;> try contradiction
  unfold Split.look at e
  unfold Split.nonzero
  unfold Split.peek
  | .inKernel pins (.ask (.peek x) k) =>
  | .inKernel pins (.ask (.scanNonzero f) k) =>
  | _ => none
  · exact .head (Step.kernel (s := s.machine) ‹_› (.answer .peek) unfenced) .start
  · exact .head (Step.kernel (s := s.machine) ‹_› (.answer .scanNonzero) unfenced) .start
  · rfl
  · rfl
-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-! Quick answers to the kernel's looks at memory, away from bytes that are pinned for writing. -/
/-- The lowest and highest frame of each buffer that is pinned for writing. -/
/-- The step of thread `i`, if it is a look. -/
@[noinline] def Split.look (K : Kernel interface κ) : Option (RunState κ) :=
def outside (spans : List (Nat × Nat)) (frame : Nat) : Bool :=
def Split.nonzero (spans : Thunk (List (Nat × Nat))) (frame : Nat) : Bool :=
def Split.peek (K : Kernel interface κ) (x : Buffer) : Option (List Byte) :=
def Split.spans : List (Nat × Nat) :=
end X86.User.Runner
import X86Run.Run.Engine.State
namespace X86.User.Runner
open Linux
theorem Split.nonzero_eq : s.nonzero i (.mk fun _ => s.spans) = s.machine.nonzero i := by
theorem Split.peek_eq (K x) : s.peek i K x = (s.machine.seenBy K i).peek K i x := by
theorem Steps.look {h : UserConfig} {K t} (e : s.look i K = some t) : Steps h K s t := by
theorem unpinned {a : Nat} (free : outside s.spans (a / pageBytes)) :
variable {κ : Type} (s : RunState κ) (i : Nat)
