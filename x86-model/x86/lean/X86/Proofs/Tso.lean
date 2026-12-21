-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
module

public import X86.Proofs.Words
public import X86.Theory.Theorems

/-! The reference, read cell by cell, is the machine of `Words`. -/

@[expose] public section
namespace X86
open Words
variable {π : Type} [DecidableEq π] {cells : Cells} {F : Nat → Nat} {p : Profile}

theorem distinct_iff {loc : Loc} : distinct loc = true ↔ loc.Nodup := by
  induction loc <;> simp_all [distinct]

theorem Cells.mem_flatten {a x} (h : x ∈ cells.loc a) : x ∈ cells.flatten := by
  induction cells generalizing a with
  | nil => cases h
  | cons c _ ih =>
    cases a
    · exact List.mem_append_left _ h
    · exact List.mem_append_right _ (ih h)

theorem Cells.apart (d : cells.disjoint = true) (a) :
    (cells.loc a).Nodup ∧ ∀ b x, x ∈ cells.loc a → x ∈ cells.loc b → a = b := by
  induction cells generalizing a with
  | nil => exact ⟨.nil, nofun⟩
  | cons c cells ih =>
    obtain ⟨first, rest, both⟩ := List.nodup_append.1 (distinct_iff.1 d)
    replace ih := ih (distinct_iff.2 rest)
    cases a with
    | zero =>
      refine ⟨first, fun b x h k => ?_⟩
      cases b
      · rfl
      · exact absurd rfl (both x h x (mem_flatten (cells := cells) k))
    | succ a =>
      refine ⟨(ih a).1, fun b x h k => ?_⟩
      cases b
      · exact absurd rfl (both x k x (mem_flatten (cells := cells) h))
      · exact congrArg _ ((ih a).2 _ x h k)

theorem Cells.holds_iff {t : Contents} {a} {v : (cells.loc a).Value} :
    t.holds ((cells.loc a).place v) = true ↔ v.toNat = cells.values t a :=
  (Contents.holds_place rfl).trans BitVec.toNat_eq

theorem Cells.value_outside (t : Contents) {bytes : Bytes} {a}
    (h : ∀ x ∈ cells.loc a, x ∉ bytes.loc) : cells.values (t.write bytes) a = cells.values t a :=
  congrArg BitVec.toNat <| Contents.read_congr _ fun x hx => by
    rw [Contents.get_write, written_outside (h x hx)]

theorem Cells.values_write (d : cells.disjoint = true) (t : Contents) (a)
    (v : (cells.loc a).Value) :
    cells.values (t.write ((cells.loc a).place v)) = put (cells.values t) (a, v.toNat) := by
  funext b
  by_cases e : b = a
  · subst e
    simp only [put, values, t.read_write_place rfl (apart d b).1 v, beq_self_eq_true, if_true]
  · rw [value_outside t fun x hx hb => e ((apart d b).2 a x hx (by rwa [Loc.place_loc] at hb))]
    simp [put, e]

namespace Words

/-- A buffer and its word-level form. If `B`, it may also hold entries without bytes. -/
inductive Lines (cells : Cells) (B : Prop) : List Ex86Entry → List Write → Prop
  | nil : Lines cells B [] []
  | cons {l q} (a) (v : (cells.loc a).Value) : Lines cells B l q →
      Lines cells B (.write ((cells.loc a).place v) :: l) ((a, v.toNat) :: q)
  | other {e l q} : B → e.bytes = [] → Lines cells B l q → Lines cells B (e :: l) q

variable {B : Prop} {l : List Ex86Entry} {w : List Write}

theorem Lines.append {l' w'} (h : Lines cells B l w) (h' : Lines cells B l' w') :
    Lines cells B (l ++ l') (w ++ w') := by
  induction h with
  | nil => exact h'
  | cons a v _ ih => exact .cons a v ih
  | other b o _ ih => exact .other b o ih

theorem Lines.values (d : cells.disjoint = true) (h : Lines cells B l w) (t : Contents) :
    cells.values (t.write (l.flatMap Ex86Entry.bytes)) = flush (cells.values t) w := by
  induction h generalizing t with
  | nil => rfl
  | cons a v _ ih =>
    exact (congrArg _ List.foldl_append).trans ((ih _).trans (Cells.values_write d t a v ▸ rfl))
  | other _ o _ ih => rw [List.flatMap_cons, o]; exact ih t

/-- An entry that leaves has no bytes or is first in the word-level buffer. -/
theorem Lines.remove {older newer : List Ex86Entry} {e} (h : Lines cells B (older ++ e :: newer) w)
    (ready : older.all (e.passes p) = true) : (e.bytes = [] ∧ Lines cells B (older ++ newer) w) ∨
      ∃ a, ∃ v : (cells.loc a).Value, ∃ r, w = (a, v.toNat) :: r ∧
        e = .write ((cells.loc a).place v) ∧ Lines cells B (older ++ newer) r := by
  induction older generalizing w with
  | nil =>
    cases h with
    | cons a v h => exact .inr ⟨a, v, _, rfl, rfl, h⟩
    | other _ o h => exact .inl ⟨o, h⟩
  | cons o older ih =>
    have ⟨passes, rest⟩ := Bool.and_eq_true_iff.1 ready
    cases h with
    | cons a v h =>
      obtain ⟨o, h⟩ | ⟨_, _, _, _, x, _⟩ := ih h rest
      · exact .inl ⟨o, .cons a v h⟩
      · cases x ▸ passes
    | other b y h =>
      obtain ⟨o, h⟩ | ⟨_, _, _, e, x, h⟩ := ih h rest
      · exact .inl ⟨o, .other b y h⟩
      · exact .inr ⟨_, _, _, e, x, .other b y h⟩

abbrev Program (π : Type) (cells : Cells) := Agent π → List (CellAccess cells)

def word : CellAccess cells → WordAccess
  | .read a v => .read a v.toNat
  | .write a v => .write a v.toNat
  | .rmw a old new => .update a old.toNat new.toNat
  | .fence | .drain => .fence

def words (g : Program π cells) : Accesses π := fun i => (g i).map word

variable {g : Program π cells} {s t : Ex86 π} {q : Queues π} {i : Agent π} {e : MemEvent}
  {h : List (Agent π × MemEvent)}

theorem words_upd {r} : words (upd g i r) = upd (words g) i (r.map word) := by
  funext j
  by_cases c : j = i <;> simp [words, upd, c]

omit [DecidableEq π] in
theorem events_words : events (words g) i = (g i).flatMap CellAccess.toTso := by
  rw [events, words, List.flatMap_map]
  exact congrArg (List.flatMap · _) (funext fun x => by cases x <;> rfl)

def Queued (cells : Cells) (B : Prop) (b : Table (Agent π) (List Ex86Entry)) (q : Queues π) :
    Prop :=
  ∀ i, Lines cells B (b.get i) (q i)

theorem Queued.set {b} (h : Queued cells B b q) (x : Lines cells B l w) :
    Queued cells B (b.set i l) (upd q i w) := fun j => by
  by_cases c : j = i <;> simp [upd, Table.get_set', c, h j, x]

theorem Lines.empty (h : Lines cells B l w) (e : l = []) : w = [] := by
  cases h <;> first | rfl | cases e

