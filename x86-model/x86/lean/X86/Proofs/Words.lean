-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
module

public import X86.Theory.Tso
public import X86.Proofs.Bytes

/-! A word-level machine with atomic updates, and its agreement with `Tso`. A locked sequence
happens at once when its read is made. -/

@[expose] public section
namespace X86.Words
variable {π : Type} [DecidableEq π]

/-- A `CellAccess` with its values as numbers. -/
inductive WordAccess
  | read (a v : Nat)
  | write (a v : Nat)
  | update (a old new : Nat)
  | fence

def WordAccess.toTso : WordAccess → List TsoEvent
  | .read a v => [.read a v]
  | .write a v => [.write a v]
  | .update a old new => [.lock, .read a old, .write a new, .unlock]
  | .fence => [.fence]

abbrev Write := Nat × Nat
abbrev Accesses (π : Type) := Agent π → List WordAccess

def put (mem : Nat → Nat) (w : Write) : Nat → Nat := fun x => if x == w.1 then w.2 else mem x
def flush (mem : Nat → Nat) (b : List Write) : Nat → Nat := b.foldl put mem
def upd {α : Type} (f : Agent π → α) (i : Agent π) (a : α) : Agent π → α :=
  fun j => if j = i then a else f j

abbrev Queues (π : Type) := Agent π → List Write

/-- The accesses take memory to `F` with empty buffers. -/
inductive Run (F : Nat → Nat) : (Nat → Nat) → Queues π → Accesses π → Prop
  | nil {q g} : (∀ i, q i = []) → (∀ i, g i = []) → Run F F q g
  | read {m q g i a r} : g i = .read a (flush m (q i) a) :: r → Run F m q (upd g i r) → Run F m q g
  | write {m q g i a v r} : g i = .write a v :: r →
      Run F m (upd q i (q i ++ [(a, v)])) (upd g i r) → Run F m q g
  | update {m q g i a v r} : g i = .update a (m a) v :: r → q i = [] →
      Run F (put m (a, v)) q (upd g i r) → Run F m q g
  | fence {m q g i r} : g i = .fence :: r → q i = [] → Run F m q (upd g i r) → Run F m q g
  | dequeue {m q g i x r} : q i = x :: r → Run F (put m x) (upd q i r) g → Run F m q g

theorem upd_self {α : Type} {f : Agent π → α} {i a} (h : f i = a) : upd f i a = f := by
  funext j; by_cases c : j = i <;> simp [upd, c, h]

theorem upd_upd {α : Type} (f : Agent π → α) (i a b) : upd (upd f i a) i b = upd f i b := by
  funext j; by_cases c : j = i <;> simp [upd, c]

theorem upd_cons {α : Type} (f : Agent π → List α) (i x l j) :
    upd f i (x :: l) j = if j = i then x :: upd f i l j else upd f i l j := by
  by_cases c : j = i <;> simp [upd, c]

theorem Run.drain {F m} {q : Queues π} {g} (i) (h : Run F (flush m (q i)) (upd q i []) g) :
    Run F m q g := by
  generalize e : q i = l at h
  induction l generalizing m q with
  | nil => simpa [flush, upd_self e] using h
  | cons x l ih => exact .dequeue e (ih (by simp [upd]) (by simpa [flush, upd_upd] using h))

theorem flush_lookup (m) (b : List Write) (a) : flush m b a = (b.reverse.lookup a).getD (m a) := by
  induction b generalizing m with
  | nil => rfl
  | cons w b ih =>
    have := ih (put m w)
    simp only [flush] at this
    simp only [flush, List.foldl_cons, this, List.reverse_cons, List.lookup_append]
    cases b.reverse.lookup a <;> cases c : a == w.1 <;> simp only [put, List.lookup, c] <;> rfl

theorem lookup_none {b : List Write} {a} : b.reverse.lookup a = none ↔ b.lookup a = none := by
  simp [List.lookup_eq_none_iff]

variable {F : Nat → Nat}

def Allows (F : Nat → Nat) (t : Tso π) (ev : Agent π → List TsoEvent) : Prop :=
  ∃ h u, Tso.lts.Trace t h u ∧ u.mem = F ∧ ∀ i, u.buffer.get i = [] ∧ eventsOf i h = ev i

theorem eventsOf_cons {α : Type} (i j : Agent π) (e : α) (h) :
    eventsOf j ((i, e) :: h) = if j = i then e :: eventsOf j h else eventsOf j h := by
  by_cases c : j = i
  · simp [eventsOf, c]
  · simp [eventsOf, c, Ne.symm c]

theorem Allows.event {t t' : Tso π} {i e ev ev'} (s : t.Step i (some e) t') (h : Allows F t' ev')
    (eq : ∀ j, ev j = if j = i then e :: ev' j else ev' j) : Allows F t ev := by
  obtain ⟨h, u, tr, hm, hh⟩ := h
  exact ⟨_, u, .event s tr, hm, fun j => by simp [eventsOf_cons, hh, eq]⟩

theorem Allows.silent {t t' : Tso π} {i ev} (s : Tso.Step t i none t') (h : Allows F t' ev) :
    Allows F t ev := h.imp fun _ x => x.imp fun _ x => ⟨.silent s x.1, x.2⟩

theorem readStep (t : Tso π) (i a) (u : t.unblocked i = true) :
    Tso.Step t i (some (.read a (flush t.mem (t.buffer.get i) a))) t := by
  rw [flush_lookup]
  cases h : (t.buffer.get i).reverse.lookup a
  · exact .readMemory u (lookup_none.1 h)
  · exact .readBuffer u h

def events (g : Accesses π) (i : Agent π) : List TsoEvent := (g i).flatMap WordAccess.toTso

theorem Allows.access {t t' : Tso π} {g : Accesses π} {i e x r} (s : t.Step i (some e) t')
    (hg : g i = x :: r) (one : x.toTso = [e]) (h : Allows F t' (events (upd g i r))) :
    Allows F t (events g) :=
  h.event s fun j => by by_cases c : j = i <;> simp [events, upd, c, hg, one]

theorem Run.toTso {m} {q : Queues π} {g} (h : Run F m q g) (b : Table (Agent π) (List Write))
    (hq : ∀ i, q i = b.get i) : Allows F ⟨m, b, none⟩ (events g) := by
  have set {q : Queues π} {b : Table (Agent π) (List Write)} (hq : ∀ i, q i = b.get i) (i l j) :
      upd q i l j = (b.set i l).get j := by simp [upd, Table.get_set', hq]
  induction h generalizing b with
  | nil e hg => exact ⟨[], _, .nil, rfl, fun i => ⟨hq i ▸ e i, by simp [eventsOf, events, hg]⟩⟩
  | read hg _ ih => exact (ih b hq).access (readStep _ _ _ rfl) (hq _ ▸ hg) rfl
  | write hg _ ih => exact (ih _ (hq _ ▸ set hq _ _)).access .write hg rfl
  | fence hg e _ ih => exact (ih b hq).access (.fence (hq _ ▸ e)) hg rfl
  | dequeue e _ ih => exact (ih _ (set hq _ _)).silent (.propagate rfl (hq _ ▸ e))
  | @update m q g i a v r hg e _ ih =>
    have hb : b.get i = [] := hq i ▸ e
    have own {m b} : Tso.unblocked ⟨m, b, some i⟩ i = true := by simp [Tso.unblocked]
    let E := events (upd g i r)
    refine .event (ev' := upd E i (.read a (m a) :: .write a v :: .unlock :: E i)) (i := i)
      (.lock rfl) ?_ fun j => by
        by_cases c : j = i <;> simp [E, events, upd, c, hg, WordAccess.toTso]
    refine .event (.readMemory own (by simp [hb])) ?_ (upd_cons E i _ _)
    refine .event .write ?_ (upd_cons E i _ _)
    refine .silent (.propagate (a := a) (v := v) (rest := []) own (by simp [Table.get_set', hb])) ?_
    refine .event (ev' := E) (i := i) (.unlock rfl (by simp [Table.get_set'])) ?_
      fun j => by by_cases c : j = i <;> simp [upd, c]
    exact ih _ fun j => by by_cases c : j = i <;> simp [Table.get_set', c, hq j, e]

/-- How far the lock holder has got, as its remaining events, program and unissued write. -/
inductive Phase : List TsoEvent → List WordAccess → List Write → Prop
  | locked {a o v r} : Phase (.read a o :: .write a v :: .unlock :: r.flatMap WordAccess.toTso)
