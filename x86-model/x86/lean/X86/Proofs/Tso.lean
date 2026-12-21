





































        e = .write ((cells.loc a).place v) ∧ Lines cells B (older ++ newer) r := by
      (ih words_upd hm (hq.set ((hq _).append (.cons _ _ .nil))))
      (toWords d trace (fun _ => rfl) ph _ fun _ => .nil).toTso (.const []) fun _ => rfl
      by_cases c : j = i
      by_cases c : j = i <;> simpa [eventsOf_cons, c, idle] using hg j
      cases b
      cases b
      exact ⟨h, u, .silent (Ex86.Internal.propagate [] _ _ a rfl) trace, ph⟩
      Lines cells B (.write ((cells.loc a).place v) :: l) ((a, v.toNat) :: q)
      obtain ⟨h, u, trace, ph⟩ := ih (s := ⟨_, _⟩) hG (hm ▸ Cells.values_write d ..) (hq.set rest)
      obtain ⟨o, h⟩ | ⟨_, _, _, _, x, _⟩ := ih h rest
      obtain ⟨o, h⟩ | ⟨_, _, _, e, x, h⟩ := ih h rest
      obtain ⟨x, r, hx, rfl, hr⟩ := List.map_eq_cons_iff.1 this.symm
      rcases x with _ | ⟨_ | _⟩ | ⟨_ | _⟩ | _ | _ <;> first | rfl | cases idle
      refine (ih done fun j => ?_).access d hx step
      refine ⟨(ih a).1, fun b x h k => ?_⟩
      refine ⟨first, fun b x h k => ?_⟩
      rfl rfl fun _ => .nil
      simp only [eventsOf_cons, if_true, List.filter_cons, idle, Bool.not_false] at this
      simpa [eventsOf, words] using hg i
      · cases x ▸ passes
      · exact .inl ⟨o, .cons a v h⟩
      · exact .inl ⟨o, .other b y h⟩
      · exact .inr ⟨_, _, _, e, x, .other b y h⟩
      · exact absurd rfl (both x h x (mem_flatten (cells := cells) k))
      · exact absurd rfl (both x k x (mem_flatten (cells := cells) h))
      · exact congrArg _ ((ih a).2 _ x h k)
      · rfl
      · simp [upd, c, hr]
      · simpa [eventsOf_cons, upd, c] using hg j
      ∃ a, ∃ v : (cells.loc a).Value, ∃ r, w = (a, v.toNat) :: r ∧
      ⟨fun i _ => ⟨rfl, (ph i).2.trans events_words.symm⟩, fun _ => rfl, nofun⟩)
    (cells.loc a).Nodup ∧ ∀ b x, x ∈ cells.loc a → x ∈ cells.loc b → a = b := by
    (h : Reaches p F t (upd g i r)) : Reaches p F s g := by
    (h : ∀ x ∈ cells.loc a, x ∉ bytes.loc) : cells.values (t.write bytes) a = cells.values t a :=
    (hg : Performs h g) : Runs (cells.values t.contents) g s := by
    (hm : cells.values s.contents = m) (hq : Queued cells False s.buffer q) : Reaches p F s g := by
    (ih : Runs F (upd g i r) t) : Runs F g s := fun q hq => by
    (ready : older.all (e.passes p) = true) : (e.bytes = [] ∧ Lines cells B (older ++ newer) w) ∨
    (v : (cells.loc a).Value) :
    cases a
    cases a with
    cases h with
    cases h with
    cases idle : e.idle
    cases Table.ext buffer (.const []) fun i => (hq i).drained (e i)
    cases this with
    cases x <;> cases e
    cases x <;> cases e
    cases x <;> cases he
    cases x <;> cases he
    cases x <;> cases he
    cases x <;> cases y <;> cases he
    cases x <;> injection e
    cases x <;> injection e
    cells.values (t.write ((cells.loc a).place v)) = put (cells.values t) (a, v.toNat) := by
    cells.values (t.write (l.flatMap Ex86Entry.bytes)) = flush (cells.values t) w := by
    exact (congrArg _ List.foldl_append).trans ((ih _).trans (Cells.values_write d t a v ▸ rfl))
    exact .access hx (.enqueue (.write _))
    exact .access hx (.load _ (by rw [Cells.holds_iff, (hq _).values d, v])) (ih words_upd rfl hq)
    exact .fence hx ((hq i).empty empty) (ih q hq)
    exact .read (by rw [← cur]; exact hx) (ih q hq)
    exact .update (cur ▸ hx) ((hq i).empty empty) (Cells.values_write d .. ▸ ih q hq)
    exact .write hx (ih _ (hq.set ((hq i).append (.cons _ _ .nil))))
    exact fun q hq => .nil (fun i => (hq i).empty (done i)) fun i => by
    exact ih q (by rwa [upd_self (List.append_nil _).symm] at this)
    exact ih q hq
    exact ofWords d (ofTso t (fun i => (ph i).1)
    exact ⟨h, u, t, mem, fun i => ⟨(ev i).1, (ev i).2.trans events_words⟩⟩
    generalize a : s.buffer.get i = l at this
    have := e ▸ hq i
    have := hq.set (i := i) ((hq i).append (.other trivial none .nil))
    have none : x.bytes = [] := by
    have ⟨passes, rest⟩ := Bool.and_eq_true_iff.1 ready
    intro q hq
    Lines cells B (l ++ l') (w ++ w') := by
    obtain ⟨first, rest, both⟩ := List.nodup_append.1 (distinct_iff.1 d)
    obtain ⟨h, u, t, mem, ev⟩ :=
    obtain ⟨mem, buffer⟩ := s
    obtain ⟨x, r, hx, e, rfl⟩ := List.map_eq_cons_iff.1 hg
    obtain ⟨x, r, hx, e, rfl⟩ := List.map_eq_cons_iff.1 hg
    obtain ⟨x, r, hx, e, rfl⟩ := List.map_eq_cons_iff.1 hg
    obtain ⟨x, r, hx, e, rfl⟩ := List.map_eq_cons_iff.1 hg
    Prop :=
    Queued cells B (b.set i l) (upd q i w) := fun j => by
    refine .access hx (.rmw _ ((hq _).drained empty) ?_) (ih words_upd ?_ hq)
    refine ⟨[], mem, .nil, hm, fun i => ?_⟩
    rename_i a old new
    rename_i a v
    replace ih := ih (distinct_iff.2 rest)
    rfl
    rw [Cells.holds_iff, (hq i).values d] at cur
    rw [Contents.get_write, written_outside (h x hx)]
    rw [List.map_eq_nil_iff.1 ((congrFun hG i).trans (hg i))]
    rw [Loc.newBytes_change] at ih
    rw [Loc.oldBytes_change, Cells.holds_iff] at cur
    simp [put, e]
    simp only [put, values, t.read_write_place rfl (apart d b).1 v, beq_self_eq_true, if_true]
    subst a
    subst a new
    subst hG
    subst hG
    subst hm hG
    subst hm hG
    t.holds ((cells.loc a).place v) = true ↔ v.toNat = cells.values t a :=
    | cons _ _ rest =>
    | cons a v h =>
    | cons a v h => exact .inr ⟨a, v, _, rfl, rfl, h⟩
    | other _ o h => exact .inl ⟨o, h⟩
    | other b => cases b
    | other b y h =>
    | succ a =>
    | zero =>
    · exact .access hx (.drain ((hq _).drained empty)) (ih words_upd hm hq)
    · exact .access hx (.mfence ((hq _).drained empty)) (ih words_upd hm hq)
    · exact .dequeue hx (Cells.values_write d .. ▸ this)
    · exact List.mem_append_left _ h
    · exact List.mem_append_right _ (ih h)
    · have := hg i
    · refine (ih done fun j => ?_).idle step idle
    · rw [Loc.newBytes_change]; exact Cells.values_write d ..
    · rwa [Loc.oldBytes_change, Cells.holds_iff]
    · rwa [o, upd_self rfl] at this
  (Contents.holds_place rfl).trans BitVec.toNat_eq
  by_cases c : j = i <;> simp [upd, Table.get_set', c, h j, x]
  by_cases c : j = i <;> simp [words, upd, c]
  by_cases c : j = i <;> simpa [eventsOf_cons, upd, c, hg, this] using ph j
  by_cases e : b = a
  cases h <;> first | rfl | cases e
  cases h <;> first | rfl | contradiction
  cases step with
  cases step with
  congrArg BitVec.toNat <| Contents.read_congr _ fun x hx => by
  exact congrArg (List.flatMap · _) (funext fun x => by cases x <;> rfl)
  funext b
  funext j
  generalize he : x.toMemory = e at step
  have : x.toMemory.idle = false := by cases x <;> rfl
  induction cells generalizing a with
  induction cells generalizing a with
  induction h generalizing t with
  induction h with
  induction loc <;> simp_all [distinct]
  induction older generalizing w with
  induction r generalizing s g with
  induction trace generalizing g with
  obtain ⟨h, u, trace, a, ph⟩ := h
  obtain ⟨older, e, newer, a, b⟩ | ⟨older, e, newer, a, b⟩ := step
  refine fun _ _ _ cells g initial _ d => ⟨?_, ?_⟩
  refine ⟨_, u, .event step trace, a, fun j => ?_⟩
  replace hx : words g i = word x :: r.map word := congrArg _ hx
  rw [events, words, List.flatMap_map]
  rw [Runs, words_upd] at ih
  {h : List (Agent π × MemEvent)}
  | .fence | .drain => .fence
  | .read a v => .read a v.toNat
  | .rmw a old new => .update a old.toNat new.toNat
  | .write a v => .write a v.toNat
  | @dequeue _ q _ i x r e _ ih =>
  | @event _ _ _ i e _ step _ ih =>
  | _ => exact ih
  | cons a v _ ih =>
  | cons a v _ ih => exact .cons a v ih
  | cons c _ ih =>
  | cons c cells ih =>
  | cons o older ih =>
  | cons {l q} (a) (v : (cells.loc a).Value) : Lines cells B l q →
  | enqueue x =>
  | enqueue y =>
  | fence hg empty _ ih =>
  | lfence => cases x <;> cases he
  | load _ cur =>
  | mfence empty | drain empty =>
  | nil : Lines cells B [] []
  | nil =>
  | nil =>
  | nil => cases h
  | nil => exact h'
  | nil => exact ⟨.nil, nofun⟩
  | nil => rfl
  | nil e hg =>
  | other _ o _ ih => rw [List.flatMap_cons, o]; exact ih t
  | other b o _ ih => exact .other b o ih
  | other {e l q} : B → e.bytes = [] → Lines cells B l q → Lines cells B (e :: l) q
  | read hg _ ih =>
  | rmw => cases idle
  | rmw _ empty cur =>
  | silent step _ ih => exact (ih done hg).internal d step
  | update hg empty _ ih =>
  | write hg _ ih =>
  · obtain ⟨o, h⟩ | ⟨_, _, _, hx, rfl, h⟩ := (a ▸ hq i).remove b <;> have := ih _ (hq.set h)
  · obtain ⟨⟨⟩, -⟩ | ⟨_, _, _, _, ⟨⟩, _⟩ := (a ▸ hq i).remove b
  · rintro ⟨_, _, trace, rfl, ph⟩
  · rintro ⟨h, u, t, rfl, ph⟩
  · rw [value_outside t fun x hx hb => e ((apart d b).2 a x hx (by rwa [Loc.place_loc] at hb))]
  · subst e
  ∀ i, Lines cells B (b.get i) (q i)
  ∀ q, Queued cells True s.buffer q → Run F (cells.values s.contents) q (words g)
  ∃ h last, (ex86Memory p).Trace s h (.idle last) ∧ cells.values last = F ∧ Performs h g
-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-! The reference, read cell by cell, is the machine of `Words`. -/
/-- A buffer and its word-level form. If `B`, it may also hold entries without bytes. -/
/-- An entry that leaves has no bytes or is first in the word-level buffer. -/
/-- The reference can make the accesses `g` and end idle with the values `F`. -/
/-- The word-level machine can run `g` from `s` and end with `F`. -/
@[expose] public section
abbrev Program (π : Type) (cells : Cells) := Agent π → List (CellAccess cells)
def Queued (cells : Cells) (B : Prop) (b : Table (Agent π) (List Ex86Entry)) (q : Queues π) :
def Reaches (p : Profile) (F : Nat → Nat) (s : Ex86 π) (g : Program π cells) : Prop :=
def Runs (F : Nat → Nat) (g : Program π cells) (s : Ex86 π) : Prop :=
def word : CellAccess cells → WordAccess
def words (g : Program π cells) : Accesses π := fun i => (g i).map word
end Words
end X86
include d
inductive Lines (cells : Cells) (B : Prop) : List Ex86Entry → List Write → Prop
module
namespace Words
namespace X86
omit [DecidableEq π] in
omit d
open Words
public import X86.Proofs.Words
public import X86.Theory.Theorems
theorem Cells.apart (d : cells.disjoint = true) (a) :
theorem Cells.holds_iff {t : Contents} {a} {v : (cells.loc a).Value} :
theorem Cells.mem_flatten {a x} (h : x ∈ cells.loc a) : x ∈ cells.flatten := by
theorem Cells.value_outside (t : Contents) {bytes : Bytes} {a}
theorem Cells.values_write (d : cells.disjoint = true) (t : Contents) (a)
theorem distinct_iff {loc : Loc} : distinct loc = true ↔ loc.Nodup := by
theorem events_words : events (words g) i = (g i).flatMap CellAccess.toTso := by
theorem ex86IsTso : Theorems.Ex86IsTso := by
theorem Lines.append {l' w'} (h : Lines cells B l w) (h' : Lines cells B l' w') :
theorem Lines.drained (h : Lines cells False l w) (e : w = []) : l = [] := by
theorem Lines.empty (h : Lines cells B l w) (e : l = []) : w = [] := by
theorem Lines.remove {older newer : List Ex86Entry} {e} (h : Lines cells B (older ++ e :: newer) w)
theorem Lines.values (d : cells.disjoint = true) (h : Lines cells B l w) (t : Contents) :
theorem ofWords (d : cells.disjoint = true) {m G} (r : Run F m q G) (hG : words g = G)
theorem Queued.set {b} (h : Queued cells B b q) (x : Lines cells B l w) :
theorem Reaches.access {x r} (hg : g i = x :: r) (step : s.Serve i x.toMemory t)
theorem Runs.access {x r} (hx : g i = x :: r) (step : s.Serve i x.toMemory t)
theorem Runs.idle (step : s.Serve i e t) (idle : e.idle = true) (ih : Runs F g t) : Runs F g s := by
theorem Runs.internal (step : s.Internal p i t) (ih : Runs F g t) : Runs F g s := fun q hq => by
theorem toWords (trace : (ex86Memory p).Trace s h t) (done : ∀ i, t.buffer.get i = [])
theorem words_upd {r} : words (upd g i r) = upd (words g) i (r.map word) := by
variable (d : cells.disjoint = true)
variable {B : Prop} {l : List Ex86Entry} {w : List Write}
variable {g : Program π cells} {s t : Ex86 π} {q : Queues π} {i : Agent π} {e : MemEvent}
variable {π : Type} [DecidableEq π] {cells : Cells} {F : Nat → Nat} {p : Profile}
