






















      Contents.get_write, written_outside inside]
    (free : ∀ a, a ∈ bytes.loc → ∀ e, e ∈ m.buffer.get i → a ∉ e.bytes.loc) :
    (m.overwrite bytes).view i = (m.view i).write bytes := by
    (m.view i).get a = m.contents.get a :=
    (new : ∀ x, x ∈ l → ∀ y, y ∈ x.bytes → P y) : AllCopies P (t.set a l) := by
    AllCopies P (m.addPrefetched a b).prefetched :=
    exact Contents.get_write ..
    y ∈ x.bytes := by
    ⟨first, List.forall_mem_map.2 fun _ _ => current _⟩, all a⟩)
  all.set (List.forall_mem_cons.2 ⟨List.forall_mem_cons.2
  all.set (List.forall_mem_map.2 fun x held y inside => all a x held y (note_bytes inside))
  by_cases inside : a ∈ bytes.loc
  cases noticed
  cases step <;> exact all.land _ _
  cases step <;> simp [Memory.drained, *]
  foldl_outside (List.forall_mem_map.2 free)
  fun a => List.forall_mem_map.2 (all a)
  intro b
  refine List.mem_cons.2 (inside.imp_right fun below => ?_)
  refine Table.ext _ _ fun a => ?_
  rw [Contents.get_write]
  rw [Prefetched.bytes, Prefetched.note, List.mem_cons] at inside
  rw [Table.get_set']
  simp [Memory.drained, Memory.setBuffer, Table.get_set', other]
  simp [Memory.seenBy_eq, Memory.pending, Memory.enqueue, Memory.setBuffer, Table.get_set']
  simp [Memory.setBuffer, Table.get_set']
  split
  split at below
  · cases below
  · exact all
  · exact all b
  · exact all.missing bytes
  · exact below
  · exact new
  · rw [seenBy_free (m := m.overwrite bytes) (free a inside), seenBy_free (free a inside)]
  · rw [written_outside inside, Memory.get_seenBy, Memory.get_seenBy, Memory.overwrite,
  ∀ a x, x ∈ t.get a → ∀ y, y ∈ x.bytes → P y
-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-! How a queue of stores changes what its agent sees. -/
/-- Every byte of every copy has the property. -/
@[expose] public section
def AllCopies (P : PAddr × Byte → Prop) (t : Table (Agent π) (List Prefetched)) : Prop :=
end
end AllCopies
end X86
end X86.User
include all
module
namespace AllCopies
namespace X86
namespace X86.User
omit [DecidableEq π] in
omit [DecidableEq π] in
omit [DecidableEq π] in
omit [DecidableEq π] in
public import X86User.Proofs.Lent
section
theorem add (b) (first : P (b, (m.codeView a).get b)) (current : ∀ x, P (x, (m.view a).get x)) :
theorem AllCopies.set {t : Table (Agent π) (List Prefetched)} {l} (all : AllCopies P t)
theorem busy_of_internal (step : m.Internal p i m') : m.drained i = false := by
theorem drained_setQueue {a q} (other : a ≠ i) : (m.setBuffer i q).drained a = m.drained a := by
theorem internal (step : m.Internal f a m') : AllCopies P m'.prefetched := by
theorem land (noticed bytes) : AllCopies P (m.land noticed bytes).prefetched := by
theorem missing (bytes) : AllCopies P (m.markMissed bytes) :=
theorem note (kind loc) : AllCopies P (m.noteWrites a kind loc).prefetched :=
theorem note_bytes {x : Prefetched} {kind loc y} (inside : y ∈ (x.note kind loc).bytes) :
theorem queue_setQueue {q} : (m.setBuffer i q).buffer.get i = q := by
theorem seenBy_enqueue (e : BufferEntry) : (m.enqueue i e).view i = (m.view i).write e.bytes := by
theorem seenBy_free {a} (free : ∀ e, e ∈ m.buffer.get i → a ∉ e.bytes.loc) :
theorem seenBy_overwrite {bytes : Bytes}
variable (all : AllCopies P m.prefetched)
variable {a : Agent π} {m m' : Memory π}
variable {P : PAddr × Byte → Prop}
variable {π : Type} [DecidableEq π] {f : Profile}
variable {π : Type} [DecidableEq π] {p : Profile} {m m' : Memory π} {i : Agent π}
