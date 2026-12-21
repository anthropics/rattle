-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
module

public import X86.Proofs.Bytes
public import X86User.Machine.Step
public import X86User.Proofs.Threads

/-! Threads, buffers, and bytes pinned to the kernel or outside the space. -/

@[expose] public section
namespace X86

theorem forwards_fewer {loc few : Loc} (within : ∀ a ∈ few, a ∈ loc) : (q : List Bytes) →
    (q.find? (overlap loc ·.loc)).all (fun x => loc.all (x.loc.contains ·)) = true →
    (q.find? (overlap few ·.loc)).all (fun x => few.all (x.loc.contains ·)) = true
  | [], _ => rfl
  | x :: q, whole => by
    rw [List.find?_cons] at whole ⊢
    cases e : overlap loc x.loc <;> rw [e] at whole
    · rw [overlap_eq_false.2 fun a m => overlap_eq_false.1 e a (within a m)]
      exact forwards_fewer within q whole
    · have covers a m := List.all_eq_true.1 whole a (within a m)
      cases few with
      | nil => cases q.find? _ <;> rfl
      | cons a =>
        rw [show overlap _ x.loc = true from List.any_eq_true.2 ⟨a, .head _, covers a (.head _)⟩]
        exact List.all_eq_true.2 covers

theorem Memory.Serve.fewer {π : Type} [DecidableEq π] {p} {m m' : Memory π} {i} {bytes few : Bytes}
    (served : m.Serve p i (.load bytes) m') (within : ∀ x ∈ few, x ∈ bytes) :
    m.Serve p i (.load few) m' := by
  cases served with
  | load _ ready current =>
    have ⟨unfenced, whole⟩ := Bool.and_eq_true_iff.1 ready
    refine .load _ (Bool.and_eq_true_iff.2 ⟨unfenced, Bool.or_eq_true_iff.2 ?_⟩)
      (List.all_eq_true.2 fun x e => List.all_eq_true.1 current x (within x e))
    exact (Bool.or_eq_true_iff.1 whole).imp_right (forwards_fewer
      (List.forall_mem_map.2 fun x e => List.mem_map_of_mem (within x e)) _)

end X86

namespace X86.User
variable {I : Interface} {κ : Type} {K : Kernel I κ} {s : UserMachine I κ} {i : Nat}
    {a : PAddr}

theorem UserMachine.get_set (s : UserMachine I κ) (i thread) :
    (s.setThread i thread).threads.get i = thread := by
  simp [UserMachine.setThread, Threads.get_set']

theorem Buffer.size_loc {x : Buffer} {space} (granted : x.accessible space = true) :
    (x.loc space).length = x.size :=
  (List.filterMap_length_eq_length.2 (List.all_eq_true.1 granted)).trans (by simp [addresses])

theorem Buffer.covers {x : Buffer} {space : AddressSpace} : space.Permits x.kind (x.loc space) :=
  fun _ inside =>
    have ⟨_, listed, e⟩ := List.mem_filterMap.1 inside
    have ⟨la, _, found⟩ := List.mem_map.1 listed
    ⟨la, found.trans e⟩

theorem Buffer.pin_intact {x : Buffer} {space} :
    (x.pin space).intact space = x.accessible space := by
  simp [pin, Pin.intact]

theorem Pin.covers {x : Pin} {space} (same : x.intact space = true) :
    space.Permits x.buffer.kind x.loc :=
  eq_of_beq (Bool.and_eq_true_iff.1 same).2 ▸ Buffer.covers

theorem mem_of_zip {loc : Loc} {bytes} (inside : a ∈ Bytes.loc (loc.zip bytes)) : a ∈ loc := by
  have ⟨x, inZip, e⟩ := List.mem_map.1 inside
  exact e ▸ (List.of_mem_zip (a := x.1) (b := x.2) inZip).1

def UserMachine.Pins (s : UserMachine I κ) (a : PAddr) : Prop :=
  ∃ i loan, loan ∈ (s.threads.get i).pinned ∧ loan.buffer.kind = .write ∧ a ∈ loan.loc

theorem UserMachine.mem_lent : a ∈ s.pinnedForWrite ↔ s.Pins a := by
  rw [pinnedForWrite, Threads.mem_flatMap rfl]
  simp [Thread.pinnedForWrite, Pins, and_assoc]

theorem UserMachine.yields_iff {x : Pin} :
    s.yields x = true ↔ x.isLooseInput = true ∨ x.loose = true ∧
    ∀ j, s.threads.get j ≠ .absent → ∀ y ∈ s.mem.prefetched.get (.processor j),
      overlap x.loc y.bytes.loc = false := by
  have absent {t : Thread I κ} : t.isAbsent = true ↔ t = .absent := by
    cases t <;> simp [Thread.isAbsent]
  simp only [yields, Bool.or_eq_true, Bool.and_eq_true, List.all_eq_true, List.mem_range, absent,
    Bool.not_eq_true']
  exact or_congr_right (and_congr_right fun _ => forall_congr' fun j =>
    ⟨fun all here => (all (Threads.lt_length here)).resolve_left here,
