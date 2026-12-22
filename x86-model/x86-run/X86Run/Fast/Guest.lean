














              (w.serves x.target).isSome && w.settled.isEmpty && w.owner == o).map fun w => (y.2, some w)
            (g.nested.find? fun w => w.tag == x.target.address >>> w.level.shift &&
          (by simp [List.isEmpty_iff.1 fresh])
          match nestedOwner r with
          y.1 == owner then
          | none => some (y.2, none)
          | some o =>
        (final cpu r la acc y.2).bind fun x =>
        (List.mem_map.2 ⟨_, List.mem_filter.2 ⟨h.first on, beq_self_eq_true _⟩, rfl⟩)), need.1⟩,
        have ⟨covers, fresh⟩ := Bool.and_eq_true_iff.1 covers
        need.2.1⟩
        refine found ▸ .hit w _ (List.mem_filter.2 ⟨?_, covers⟩) serves
        simp [GuestTlb.current, on, same, h.second w rfl]
      (.linear la acc) none (.ok a) v.guest := by
      else none
      exact List.mem_filterMap.2 ⟨p.1, List.mem_filter.2 ⟨.tail _ (List.mem_append_right _
      fun _ same => Option.some.inj same ▸ List.mem_of_find?_eq_some e⟩
      if ((y.2.tag == low >>> y.2.level.shift && isPage y.2 && !y.2.unmarked r acc) || !r.cr0.pg) &&
      next => cases found
      next covers serves =>
      refine ⟨List.mem_append_left _ ?_, need.2.2⟩
      simp only [Fast.second] at found
      simp only [on, if_true]
      simp only [Option.ite_none_right_eq_some, Option.filter_eq_some_iff] at need
      split at found
    (a : Nat) : Nat → Bool
    (found : spans (cfg.cpu i) cfg.isRam v.regs.paging (codeAccess v.regs) p la a size = true) :
    (found : through (cfg.cpu i) cfg.isRam v.regs.paging la acc p = some a) :
    (if r.cr0.pg then g.linear else [(owner, .root r)]).findSome? fun y =>
    exact own ▸ member
    exact ⟨h.1, member, (congrArg some this.2).trans o.symm,
    exact ⟨h.quiet (beq_iff_eq.1 here), ih rest⟩
    have := List.find?_some e
    have owner := h.owner.trans (nestedOwner_eq _)
    have ⟨here, rest⟩ := Bool.and_eq_true_iff.1 found
    Maps s i v la a size := by
    match second isRam r x.target p.2 with
    match w.covers x.address && w.settled.isEmpty, w.serves x with
    next off => cases need; simp [off]
    next on =>
    obtain ⟨_, _ | w⟩ := p
    obtain ⟨w, e, rfl⟩ := Option.map_eq_some_iff.1 found
    Option PAddr :=
    Quiet s i v (.translate la acc) (.ok a) := fun _ _ => by
    refine .nested x needed ?_ (Bool.or_eq_true_iff.2 (.inl last))
    rw [if_pos on] at member
    simp only [Bool.and_eq_true, beq_iff_eq] at this
    simp only [final, GuestTlb.nestedAccesses, Tlb.lookup] at need ⊢
    split at need
    | .ept root c => .ept root c
    | .npt _ c => .npt s.asid c s.host
    | .ok a => some a
    | _ => none
    | _, _ => .unmodelled
    | true, some page => w.address page isRam r x
    · exact found ▸ .unnested (Option.map_eq_none_iff.1 owner.symm)
    · obtain ⟨root, on, same⟩ := Option.map_eq_some_iff.1 owner.symm
  (final cpu r la acc p.1).bind fun x =>
  else none
  else some ⟨⟨la.toNat, acc, .page true true true, writeBackType⟩, true⟩
  exact .alone (.answer rfl (.translate (.guest answer (Bool.or_eq_true_iff.2 (.inl h.inside))))) rfl
  first : r.cr0.pg = true → (r.owner, p.1) ∈ g.linear
  have answer : GuestTlb.Translate cfg.profile (cfg.cpu i) cfg.isRam v.regs.paging v.guest
  have ⟨needed, last⟩ : x ∈ v.guest.nestedAccesses (cfg.cpu i) v.regs.paging (.linear la acc) ∧ x.final = true := by
  if r.cr0.pg then if w.covers r la then (w.nestedAccess cpu r la acc).filter (·.final) else none
  if r.inGuest then
  induction size generalizing la a with
  inside : r.inGuest = true
  let (owner, low) := (r.owner, la.toNat % 2 ^ r.cr4.linearBits)
  next o =>
  next o => cases found; exact ⟨h.1, member, o.symm, fun _ e => nomatch e⟩
  obtain ⟨x, need, found⟩ := Option.bind_eq_some_iff.1 found
  obtain ⟨y, member, found⟩ := List.exists_of_findSome?_eq_some h.2
  obtain ⟨⟨-, own⟩, x, -, found⟩ := found
  owner : p.2.map (·.owner) = nestedOwner r
  r.space.bind fun s => s.nested.map fun
  rcases r.space with _ | ⟨_, _ | _ | _, _⟩ <;> rfl
  rename_i found
  replace h := And.intro h.1 trivial
  replace member (on : r.cr0.pg = true) : (r.owner, y.2) ∈ g.linear := by
  second : ∀ w, p.2 = some w → w ∈ g.nested
  simp only [Option.ite_none_right_eq_some, beq_iff_eq, Option.bind_eq_some_iff] at found
  simp only [pair, Option.ite_none_right_eq_some, Bool.and_eq_true] at h
  split at found
  split at found <;> cases found
  unfold nestedOwner NestedWalk.root
  | 0 => true
  | none => GuestTlb.unnestedAddress isRam r x
  | size + 1 => through cpu isRam r la acc p == some a && spans cpu isRam r acc p (la + 1#64) (a + 1) size
  | some w =>
  | succ _ ih =>
  | zero => trivial
-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-! Translation in a guest, through a held walk of each table. -/
/-- The newest walks that serve the access. Without paging the first is not used. -/
abbrev Pair := Walk × Option NestedWalk
def final (cpu : CpuModel) (r : Paging) (la : Bits 64) (acc : Access) (w : Walk) : Option NestedAccess :=
def isPage (w : Walk) : Bool := w.result matches .page _
def nestedOwner (r : Paging) : Option NestedOwner :=
def pair (cpu : CpuModel) (g : GuestTlb) (r : Paging) (la : Bits 64) (acc : Access) : Option Pair :=
def second (isRam : PAddr → Bool) (r : Paging) (x : GuestAccess) : Option NestedWalk → Translation
def spans (cpu : CpuModel) (isRam : PAddr → Bool) (r : Paging) (acc : Access) (p : Pair) (la : Bits 64)
def through (cpu : CpuModel) (isRam : PAddr → Bool) (r : Paging) (la : Bits 64) (acc : Access) (p : Pair) :
end X86.Fast
import X86Run.Fast.Paging
namespace X86.Fast
structure Paired (g : GuestTlb) (r : Paging) (p : Pair) : Prop where
theorem nestedOwner_eq (r) : nestedOwner r = (NestedWalk.root r).map (·.owner) := by
theorem pair_sound {cpu g r p} (h : pair cpu g r la acc = some p) : Paired g r p := by
theorem Paired.maps {p size} (h : Paired v.guest v.regs.paging p)
theorem Paired.quiet {p} (h : Paired v.guest v.regs.paging p)
variable {n : Nat} {cfg : Config n} {σ : Type} [Ram σ] {s : X86Machine n} {i : Fin n}
variable {v : View cfg σ} {la : Bits 64} {acc : Access} {a : Nat}
