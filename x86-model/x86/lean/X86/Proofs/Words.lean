



































            (by rw [inv.free o]; rfl) ⟨by simp [upd, Table.get_set'], hev⟩))
            (by simpa [hb, flush] using hm) ⟨by simp [e0, hb], hg ▸ hev⟩)
            rfl (by simp [upd]) (hx ▸ hg ▸ Phase.locked) (by simp [hq, inv.free f])))
          (by rw [hev, hg]; exact .written) (by simpa [Table.get_set'] using hm))
          (by rw [hm, hb, Table.get_set', if_pos rfl]; rfl))
          (ih (inv.unlocked (fun j c => by simp [upd, Table.get_set', c]) only o
          exact .drain i (ih (inv.locked (fun j c => by simp [upd, eventsOf_cons, c]) (f ▸ nofun)
          exact ih (inv.unlocked (fun j c => by simp [eventsOf_cons, c]) only rfl
          o rfl rfl (by simp [upd, Table.get_set', hq, hx])))
          only o e0 (x := [(a, v)]) (by simpa [hev, upd] using Phase.read) (by simp [hm, flush])))
        by_cases c : j = i <;> simp [E, events, upd, c, hg, WordAccess.toTso]
        cases s
        cases s with
        exact .read (hq ▸ inv.free this ▸ hg) (ih (still hx))
        exact .update (hm ▸ hg) e0 (ih (inv.locked (fun j c => by simp [upd, eventsOf_cons, c])
        exact .write hg (ih (inv.beside (fun j c => by simp [upd, eventsOf_cons, Table.get_set', c])
        exact ih (inv.locked (fun j c => by simp [eventsOf_cons, Table.get_set', c]) only o e0
        exact ih (inv.locked (fun j c => by simp [Table.get_set', c]) only o e p
        have : t'.owner = none := by cases c : t'.owner <;> simp_all [Tso.unblocked]
        have ⟨hq, hev⟩ := inv.others i (o ▸ nofun)
        inv.beside (fun j c => by simp [upd, eventsOf_cons, c]) o rfl rfl ⟨hq, by simp [upd, hx]⟩
        List.cons.injEq] at hx <;> obtain ⟨rfl, hx⟩ := hx
        obtain rfl := only k o
        obtain ⟨e, x, p, hm⟩ := inv.held k o
        obtain ⟨rfl, _, rfl⟩ := rd _ _ rfl
        refine .dequeue (i := i) (hq.trans hb)
        simp only [List.append_nil] at hm
        t' = t ∧ t.unblocked i = true ∧ v = flush t.mem (t.buffer.get i) a := by
        | fence hb => exact .fence hg (hq.trans hb) (ih (still hx))
        | lock f =>
        | unlock _ hb =>
      (.lock rfl) ?_ fun j => by
      (.update a o v :: r) []
      cases o : t.owner with
      cases p with
      cases s with
      cases x <;> simp only [WordAccess.toTso, List.cons_append, List.nil_append,
      fun j => by by_cases c : j = i <;> simp [upd, c]
      generalize hev : eventsOf i h = ev at p
      generalize hg : g i = gi at p
      have only : ∀ j, t.owner = some j → j = i := fun j o => by simpa [Tso.unblocked, o] using u
      have still (hx : eventsOf i h = r.flatMap WordAccess.toTso) : Ahead t h m q (upd g i r) :=
      obtain ⟨e0, x, p, hm⟩ := inv.held i o
      obtain ⟨x, r, hg, hx⟩ := head_toTso hev
      rintro a v rfl
      Run F (put m (a, v)) q (upd g i r) → Run F m q g
      Run F m (upd q i (q i ++ [(a, v)])) (upd g i r) → Run F m q g
      simp only [eventsOf_cons, if_true] at hev
      simp only [eventsOf_cons, if_true] at p
      upd q i l j = (b.set i l).get j := by simp [upd, Table.get_set', hq]
      | @locked a old v r =>
      | none =>
      | read =>
      | readBuffer u l => exact ⟨rfl, u, by simp [flush_lookup, l]⟩
      | readMemory u l => exact ⟨rfl, u, by simp [flush_lookup, lookup_none.2 l]⟩
      | some k =>
      | written =>
      · cases s
      · cases s with
      · cases s with
      · obtain ⟨rfl, u, rfl⟩ := rd _ _ rfl
    (done : ∀ i, u.buffer.get i = []) {m q g} (inv : Ahead t h m q g) : Run u.mem m q g := by
    (eq : ∀ j, ev j = if j = i then e :: ev' j else ev' j) : Allows F t ev := by
    (g : Accesses π) : Prop where
    (g g' : Accesses π) : Prop :=
    (hg : g i = x :: r) (one : x.toTso = [e]) (h : Allows F t' (events (upd g i r))) :
    (hq : ∀ i, q i = b.get i) : Allows F ⟨m, b, none⟩ (events g) := by
    (own : q' i = t'.buffer.get i ∧ eventsOf i h' = (g' i).flatMap WordAccess.toTso) :
    (own : q' i = t'.buffer.get i ∧ eventsOf i h' = (g' i).flatMap WordAccess.toTso) :
    Ahead t' h' m q' g' := by
    Ahead t' h' m' q' g' :=
    Ahead t' h' m' q' g' :=
    Allows F t (events g) :=
    Allows F t ev := h.imp fun _ x => x.imp fun _ x => ⟨.silent s x.1, x.2⟩
    by_cases o : t.owner = some i
    cases b.reverse.lookup a <;> cases c : a == w.1 <;> simp only [put, List.lookup, c] <;> rfl
    cases e : g i with
    cases s with
    eventsOf j ((i, e) :: h) = if j = i then e :: eventsOf j h else eventsOf j h := by
    exact ih _ fun j => by by_cases c : j = i <;> simp [Table.get_set', c, hq j, e]
    fun f => mem ▸ inv.free (owner ▸ f), fun j oj => ?_⟩
    g' j = g j
    have := (inv.others i (o i)).2
    have := ih (put m w)
    have hb : b.get i = [] := hq i ▸ e
    have o : ∀ i, t.owner ≠ some i := fun i o => by obtain ⟨_, _, p, _⟩ := inv.held i o; cases p
    have own {m b} : Tso.unblocked ⟨m, b, some i⟩ i = true := by simp [Tso.unblocked]
    have rd : ∀ a v, e = .read a v →
    let E := events (upd g i r)
    q i = [] ∧ ∃ x, Phase (eventsOf i h) (g i) x ∧ m = flush t.mem (t.buffer.get i ++ x)
    q i = t.buffer.get i ∧ eventsOf i h = (g i).flatMap WordAccess.toTso
    q' j = t'.buffer.get j ∧ eventsOf j h' = (g' j).flatMap WordAccess.toTso := by
    refine .event (.readMemory own (by simp [hb])) ?_ (upd_cons E i _ _)
    refine .event (ev' := E) (i := i) (.unlock rfl (by simp [Table.get_set'])) ?_
    refine .event (ev' := upd E i (.read a (m a) :: .write a v :: .unlock :: E i)) (i := i)
    refine .event .write ?_ (upd_cons E i _ _)
    refine .nil (fun i => by simp [(inv.others i (o i)).1, done]) fun i => ?_
    refine .silent (.propagate (a := a) (v := v) (rest := []) own (by simp [Table.get_set', hb])) ?_
    replace ih := @ih done
    replace ih := @ih done
    Run F m q g := by
    rw [inv.free (Option.eq_none_iff_forall_ne_some.2 o)]
    simp only [flush, List.foldl_cons, this, List.reverse_cons, List.lookup_append]
    simp only [flush] at this
    Tso.Step t i (some (.read a (flush t.mem (t.buffer.get i) a))) t := by
    upd f i (x :: l) j = if j = i then x :: upd f i l j else upd f i l j := by
    {x} (phase : Phase (eventsOf i h') (g' i) x) (mem : m' = flush t'.mem (t'.buffer.get i ++ x)) :
    | @propagate a v rest u hb =>
    | cons x r => cases x <;> simp [e, eventsOf, WordAccess.toTso] at this
    | nil => rfl
    · have only : ∀ j, t.owner = some j → j = i := fun j oj => Option.some.inj (oj.symm.trans o)
    · obtain ⟨hq, hev⟩ := inv.others i o
    ∃ x r, g = x :: r ∧ e :: l = x.toTso ++ r.flatMap WordAccess.toTso := by
   fun _ => mem, fun _ oj => nomatch owner.symm.trans oj⟩
   fun _ oj => Option.some.inj (owner.symm.trans oj) ▸ ⟨empty, x, phase, mem⟩⟩
   fun f => (nomatch owner.symm.trans f),
  (frame : Frame i t t' h h' q q' g g')
  by_cases c : j = i
  by_cases c : j = i <;> simp [upd, c]
  cases g
  cases h : (t.buffer.get i).reverse.lookup a
  exact inv.held j (owner ▸ oj)
  exact inv.others j o
  exact ⟨_, u, .event s tr, hm, fun j => by simp [eventsOf_cons, hh, eq]⟩
  free : t.owner = none → m = t.mem
  fun j => if j = i then a else f j
  funext j; by_cases c : j = i <;> simp [upd, c, h]
  funext j; by_cases c : j = i <;> simp [upd, c]
  generalize e : q i = l at h
  h.event s fun j => by by_cases c : j = i <;> simp [events, upd, c, hg, one]
  have set {q : Queues π} {b : Table (Agent π) (List Write)} (hq : ∀ i, q i = b.get i) (i l j) :
  held : ∀ i, t.owner = some i →
  induction b generalizing m with
  induction h generalizing b with
  induction l generalizing m q with
  induction tr generalizing m q g with
  obtain ⟨a, b, c, d⟩ := frame j fun e => o (owner ▸ e ▸ oj)
  obtain ⟨a, b, c, d⟩ := frame j ne
  obtain ⟨h, u, tr, hm, hh⟩ := h
  others : ∀ i, t.owner ≠ some i →
  refine ⟨fun j oj => if c : j = i then c ▸ own else inv.other frame c (owner ▸ oj),
  rw [a, b, c, d, mem]
  rw [a, b, c, d]
  rw [flush_lookup]
  simp [List.lookup_eq_none_iff]
  | .fence => [.fence]
  | .read a v => [.read a v]
  | .update a old new => [.lock, .read a old, .write a new, .unlock]
  | .write a v => [.write a v]
  | @event t t' _ i e h s _ ih =>
  | @nil t =>
  | @silent t _ _ i h s _ ih =>
  | @update m q g i a v r hg e _ ih =>
  | cons w b ih =>
  | cons x l ih => exact .dequeue e (ih (by simp [upd]) (by simpa [flush, upd_upd] using h))
  | dequeue e _ ih => exact (ih _ (set hq _ _)).silent (.propagate rfl (hq _ ▸ e))
  | dequeue {m q g i x r} : q i = x :: r → Run F (put m x) (upd q i r) g → Run F m q g
  | fence
  | fence hg e _ ih => exact (ih b hq).access (.fence (hq _ ▸ e)) hg rfl
  | fence {m q g i r} : g i = .fence :: r → q i = [] → Run F m q (upd g i r) → Run F m q g
  | locked {a o v r} : Phase (.read a o :: .write a v :: .unlock :: r.flatMap WordAccess.toTso)
  | nil => rfl
  | nil => simpa [flush, upd_self e] using h
  | nil e hg => exact ⟨[], _, .nil, rfl, fun i => ⟨hq i ▸ e i, by simp [eventsOf, events, hg]⟩⟩
  | nil {q g} : (∀ i, q i = []) → (∀ i, g i = []) → Run F F q g
  | read (a v : Nat)
  | read hg _ ih => exact (ih b hq).access (readStep _ _ _ rfl) (hq _ ▸ hg) rfl
  | read {a v r} : Phase (.write a v :: .unlock :: r.flatMap WordAccess.toTso) r [(a, v)]
  | read {m q g i a r} : g i = .read a (flush m (q i) a) :: r → Run F m q (upd g i r) → Run F m q g
  | update (a old new : Nat)
  | update {m q g i a v r} : g i = .update a (m a) v :: r → q i = [] →
  | write (a v : Nat)
  | write hg _ ih => exact (ih _ (hq _ ▸ set hq _ _)).access .write hg rfl
  | write {m q g i a v r} : g i = .write a v :: r →
  | written {r} : Phase (.unlock :: r.flatMap WordAccess.toTso) r []
  · exact .readBuffer u h
  · exact .readMemory u (lookup_none.1 h)
  · exact ⟨_, _, rfl, h⟩
  · simp [eventsOf, c, Ne.symm c]
  · simp [eventsOf, c]
  · simp at h
  ∀ j, j ≠ i → t'.buffer.get j = t.buffer.get j ∧ eventsOf j h' = eventsOf j h ∧ q' j = q j ∧
  ∃ h u, Tso.lts.Trace t h u ∧ u.mem = F ∧ ∀ i, u.buffer.get i = [] ∧ eventsOf i h = ev i
  ⟨fun j _ => if c : j = i then c ▸ own else inv.other frame c fun e => c (o j e),
  ⟨fun j oj => inv.other frame (fun c => oj (c ▸ owner)) fun e => oj (o j e ▸ owner),
-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-! A word-level machine with atomic updates, and its agreement with `Tso`. A locked sequence
/-- A `CellAccess` with its values as numbers. -/
/-- A step that leaves memory and the lock alone, by an agent without the lock. -/
/-- Agents other than `i` are unchanged. -/
/-- How far the lock holder has got, as its remaining events, program and unissued write. -/
/-- The accesses take memory to `F` with empty buffers. -/
@[expose] public section
abbrev Accesses (π : Type) := Agent π → List WordAccess
abbrev Queues (π : Type) := Agent π → List Write
abbrev Write := Nat × Nat
def Allows (F : Nat → Nat) (t : Tso π) (ev : Agent π → List TsoEvent) : Prop :=
def events (g : Accesses π) (i : Agent π) : List TsoEvent := (g i).flatMap WordAccess.toTso
def flush (mem : Nat → Nat) (b : List Write) : Nat → Nat := b.foldl put mem
def Frame (i : Agent π) (t t' : Tso π) (h h' : List (Agent π × TsoEvent)) (q q' : Queues π)
def put (mem : Nat → Nat) (w : Write) : Nat → Nat := fun x => if x == w.1 then w.2 else mem x
def upd {α : Type} (f : Agent π → α) (i : Agent π) (a : α) : Agent π → α :=
def WordAccess.toTso : WordAccess → List TsoEvent
end Ahead
end X86.Words
happens at once when its read is made. -/
include inv frame
inductive Phase : List TsoEvent → List WordAccess → List Write → Prop
inductive Run (F : Nat → Nat) : (Nat → Nat) → Queues π → Accesses π → Prop
inductive WordAccess
module
namespace Ahead
namespace X86.Words
public import X86.Proofs.Bytes
public import X86.Theory.Tso
structure Ahead (t : Tso π) (h : List (Agent π × TsoEvent)) (m : Nat → Nat) (q : Queues π)
theorem Allows.access {t t' : Tso π} {g : Accesses π} {i e x r} (s : t.Step i (some e) t')
theorem Allows.event {t t' : Tso π} {i e ev ev'} (s : t.Step i (some e) t') (h : Allows F t' ev')
theorem Allows.silent {t t' : Tso π} {i ev} (s : Tso.Step t i none t') (h : Allows F t' ev) :
theorem beside (o : t.owner ≠ some i) (owner : t'.owner = t.owner) (mem : t'.mem = t.mem)
theorem eventsOf_cons {α : Type} (i j : Agent π) (e : α) (h) :
theorem flush_lookup (m) (b : List Write) (a) : flush m b a = (b.reverse.lookup a).getD (m a) := by
theorem head_toTso {e l} {g : List WordAccess} (h : e :: l = g.flatMap WordAccess.toTso) :
theorem locked (o : ∀ j, t.owner = some j → j = i) (owner : t'.owner = some i) (empty : q' i = [])
theorem lookup_none {b : List Write} {a} : b.reverse.lookup a = none ↔ b.lookup a = none := by
theorem ofTso {t u : Tso π} {h} (tr : Tso.lts.Trace t h u)
theorem other {j} (ne : j ≠ i) (o : t.owner ≠ some j) :
theorem readStep (t : Tso π) (i a) (u : t.unblocked i = true) :
theorem Run.drain {F m} {q : Queues π} {g} (i) (h : Run F (flush m (q i)) (upd q i []) g) :
theorem Run.toTso {m} {q : Queues π} {g} (h : Run F m q g) (b : Table (Agent π) (List Write))
theorem unlocked (o : ∀ j, t.owner = some j → j = i) (owner : t'.owner = none) (mem : m' = t'.mem)
theorem upd_cons {α : Type} (f : Agent π → List α) (i x l j) :
theorem upd_self {α : Type} {f : Agent π → α} {i a} (h : f i = a) : upd f i a = f := by
theorem upd_upd {α : Type} (f : Agent π → α) (i a b) : upd (upd f i a) i b = upd f i b := by
variable {F : Nat → Nat}
variable {t t' : Tso π} {h h' m m' q q' g g'} {i : Agent π} (inv : Ahead t h m q g)
variable {π : Type} [DecidableEq π]
