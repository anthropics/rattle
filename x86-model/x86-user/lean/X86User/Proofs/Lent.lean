
































        exact List.all_eq_true.2 covers
        rw [show overlap _ x.loc = true from List.any_eq_true.2 ⟨a, .head _, covers a (.head _)⟩]
      (List.all_eq_true.2 fun x e => List.all_eq_true.1 current x (within x e))
      (List.forall_mem_map.2 fun x e => List.mem_map_of_mem (within x e)) _)
      (mem_lent.1 p)⟩))).trans ((Contents.holds_place rfl).1 served.found).symm
      a ∈ loc := by
      cases few with
      exact forwards_fewer within q whole
      fun all _ => Classical.or_iff_not_imp_left.2 all⟩)
      if x.kind == .read then loc.map (s.memView i).get else [] := by
      overlap x.loc y.bytes.loc = false := by
      | cons a =>
      | nil => cases q.find? _ <;> rfl
    (fills : s.copyingTo i loc whole parts = true) (inside : a ∈ parts.loc) :
    (free : ∀ a, a ∈ loc → ¬ s.Pins a) : v = old :=
    (j) : ∃ loc, t.threads.get j = (s.threads.get j).contest loc := by
    (known : s.mem.contents.holds (dropLoc s.pinnedForWrite (loc.place v)) = true)
    (mem_without.2 ⟨e, fun p => free _ (loc.place_loc v ▸ List.mem_map_of_mem e)
    (q.find? (overlap few ·.loc)).all (fun x => few.all (x.loc.contains ·)) = true
    (q.find? (overlap loc ·.loc)).all (fun x => loc.all (x.loc.contains ·)) = true →
    (s.input i junk [⟨x, loc, true⟩]).length = if x.kind == .read then loc.length else 0 := by
    (s.setThread i thread).threads.get i = thread := by
    (served : m.Serve p i (.load bytes) m') (within : ∀ x ∈ few, x ∈ bytes) :
    (served : s.Serves h i (.load (loc.place v)) m) :
    (served : s.Serves h i (.rmw who (loc.change old (f old))) m) :
    (served : s.Serves h i (.rmw who (loc.change old new)) m) :
    (x.loc space).length = x.size :=
    (x.pin space).intact space = x.accessible space := by
    (∃ loan, loan ∈ (s.threads.get i).pinned ∧ loan.buffer.kind = .write ∧ a ∈ loan.loc) ∧
    Bool.not_eq_true']
    by_cases own : j = i
    cases e : overlap loc x.loc <;> rw [e] at whole
    cases t <;> simp [Thread.isAbsent]
    Contents.holds_iff.1 served.found x (mem_without.1 e).1)
    exact (Bool.or_eq_true_iff.1 whole).imp_right (forwards_fewer
    have ⟨_, listed, e⟩ := List.mem_filterMap.1 inside
    have ⟨la, _, found⟩ := List.mem_map.1 listed
    have ⟨unfenced, whole⟩ := Bool.and_eq_true_iff.1 ready
    List.filter_eq_nil_iff.2 fun y e p => free y e (mem_lent.1 (List.contains_iff_mem.1 p))
    m.Serve p i (.load few) m' := by
    refine .load _ (Bool.and_eq_true_iff.2 ⟨unfenced, Bool.or_eq_true_iff.2 ?_⟩)
    rw [List.find?_cons] at whole ⊢
    s.disturbed i = none := by
    s.input i junk [⟨x, loc, true⟩] =
    s.mem.contents.holds (loc.place old) = true := by
    s.yields x = true ↔ x.isLooseInput = true ∨ x.loose = true ∧
    simp [contest, contested, Pins.underLoose]
    space.Permits x.buffer.kind x.loc :=
    t.contest loc = t ∧ t.contested = [] := by
    Threads.get (t.map (Thread.contest loc)) j = (t.get j).contest loc :=
    UserAnswer h K s i r (.load loc) v r m :=
    UserAnswer h K s i r (.rmw who loc f) old r m :=
    {a : PAddr}
    {j} : t.threads.get j = .absent ↔ s.threads.get j = .absent :=
    {m} (served : s.Serves h i (.rmw who (loc.change old new)) m)
    · exact ⟨[], ((Threads.get_set' ..).trans (if_neg own)).trans (Thread.contest_nil _).symm⟩
    · have covers a m := List.all_eq_true.1 whole a (within a m)
    · rw [overlap_eq_false.2 fun a m => overlap_eq_false.1 e a (within a m)]
    · subst own; exact ⟨_, s.get_set ..⟩
    ∀ j, s.threads.get j ≠ .absent → ∀ y ∈ s.mem.prefetched.get (.processor j),
    ∃ x, x ∈ (K.effectOf s.kernel a).next :=
    ⟨fun all here => (all (Threads.lt_length here)).resolve_left here,
    ⟨la, found.trans e⟩
  ((Contents.holds_place rfl).1 (Contents.holds_iff.2 fun x e => Contents.holds_iff.1 known x
  (List.filterMap_length_eq_length.2 (List.all_eq_true.1 granted)).trans (by simp [addresses])
  (step.threads j).elim fun _ e => e ▸ Thread.contest_absent
  .load [] nofun (served.fewer fun _ x => (mem_without.1 x).1)
  .rmw old served (Contents.holds_iff.2 fun x e =>
  cases e : x.kind == .read <;> simp [input, Pin.isLooseInput, e]
  cases e : x.kind == .read <;> simp [Pin.isLooseInput, Contents.write, e]
  cases served with
  cases served with
  cases step with
  cases t <;> simp [contest]
  eq_of_beq (Bool.and_eq_true_iff.1 same).2 ▸ Buffer.covers
  exact e ▸ (List.of_mem_zip (a := x.1) (b := x.2) inZip).1
  exact or_congr_right (and_congr_right fun _ => forall_congr' fun j =>
  exact ⟨by simpa [Thread.pinnedForWrite, and_assoc] using this.1.1, this.1.2⟩
  fun _ inside =>
  have : junk.filter ((s.setThread i .absent).pinnedForWrite.contains ·.1) = [] :=
  have := List.all_eq_true.1 fills a (List.mem_append_right _ inside)
  have absent {t : Thread I κ} : t.isAbsent = true ↔ t = .absent := by
  have ⟨x, inZip, e⟩ := List.mem_map.1 inside
  List.exists_mem_of_ne_nil _ (by simpa using (Bool.and_eq_true_iff.1 ok).2)
  rcases t with _ | _ | _ | ⟨⟨_, _, _⟩⟩ <;> cases none <;>
  rw [disturbed, calm]; split <;> rfl
  rw [input, this]
  rw [pinnedForWrite, Threads.mem_flatMap rfl]
  simp [dropLoc]
  simp [pin, Pin.intact]
  simp [Thread.pinnedForWrite, Pins, and_assoc]
  simp [UserMachine.setThread, Threads.get_set']
  simp only [Bool.and_eq_true, List.contains_iff_mem] at this
  simp only [yields, Bool.or_eq_true, Bool.and_eq_true, List.all_eq_true, List.mem_range, absent,
  Threads.get_map _ rfl
  | @contest i =>
  | [], _ => rfl
  | _ => exact ⟨[], (Thread.contest_nil _).symm⟩
  | act => exact ⟨_, s.threads.get_contest ..⟩
  | load _ ready current =>
  | rmw _ _ _ current => exact Loc.oldBytes_change .. ▸ current
  | user _ step => cases step
  | x :: q, whole => by
  ∃ i loan, loan ∈ (s.threads.get i).pinned ∧ loan.buffer.kind = .write ∧ a ∈ loan.loc
-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-! Threads, buffers, and bytes pinned to the kernel or outside the space. -/
/-- An update that meets no pinned byte gets what memory holds. -/
@[expose] public section
def UserMachine.Pins (s : UserMachine I κ) (a : PAddr) : Prop :=
end X86
end X86.User
module
namespace X86
namespace X86.User
public import X86.Proofs.Bytes
public import X86User.Machine.Step
public import X86User.Proofs.Threads
theorem Buffer.covers {x : Buffer} {space : AddressSpace} : space.Permits x.kind (x.loc space) :=
theorem Buffer.pin_intact {x : Buffer} {space} :
theorem Buffer.size_loc {x : Buffer} {space} (granted : x.accessible space = true) :
theorem forwards_fewer {loc few : Loc} (within : ∀ a ∈ few, a ∈ loc) : (q : List Bytes) →
theorem mem_of_zip {loc : Loc} {bytes} (inside : a ∈ Bytes.loc (loc.zip bytes)) : a ∈ loc := by
theorem mem_without {loc bytes x} : x ∈ dropLoc loc bytes ↔ x ∈ bytes ∧ x.1 ∉ loc := by
theorem Memory.Serve.fewer {π : Type} [DecidableEq π] {p} {m m' : Memory π} {i} {bytes few : Bytes}
theorem Pin.covers {x : Pin} {space} (same : x.intact space = true) :
theorem Step.absent {isa} {h : UserConfig} {e t} (step : Step isa h K s (.background, e) t)
theorem Step.threads {isa} {h : UserConfig} {e t} (step : Step isa h K s (.background, e) t)
theorem Thread.contest_absent {t : Thread I κ} {loc} : t.contest loc = .absent ↔ t = .absent := by
theorem Thread.contest_nil (t : Thread I κ) : t.contest [] = t := by cases t <;> rfl
theorem Thread.contest_unpinned {t : Thread I κ} {loc} (none : t.pinned = []) :
theorem Threads.get_contest (t : Threads I κ) (loc j) :
theorem UserAnswer.exact {h : UserConfig} {r loc v m}
theorem UserAnswer.update {h : UserConfig} {r who loc f old m}
theorem UserMachine.fills_within {loc : Loc} {whole parts : Bytes}
theorem UserMachine.get_set (s : UserMachine I κ) (i thread) :
theorem UserMachine.input_length {junk x loc} :
theorem UserMachine.input_one {junk x loc} (free : ∀ y ∈ junk, ¬ (s.setThread i .absent).Pins y.1) :
theorem UserMachine.mem_lent : a ∈ s.pinnedForWrite ↔ s.Pins a := by
theorem UserMachine.next_of_accepts {a} (ok : s.accepts K a) :
theorem UserMachine.Serves.exact {h : UserConfig} {who} {loc : Loc} {old new v : loc.Value}
theorem UserMachine.Serves.found {h : UserConfig} {who} {loc : Loc} {old new : loc.Value} {m}
theorem UserMachine.undisturbed (calm : (s.threads.get i).contested = []) :
theorem UserMachine.yields_iff {x : Pin} :
variable {I : Interface} {κ : Type} {K : Kernel I κ} {s : UserMachine I κ} {i : Nat}
