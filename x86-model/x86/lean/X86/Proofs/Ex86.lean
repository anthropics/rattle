-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
module

public import X86.Proofs.Bytes
public import X86.Theory.Theorems

/-! Memory and the reference simulate each other. The reference cannot buffer an MFENCE, so it owes
that event, and those buffered behind it, until the fence leaves. It owes what was buffered at the
start until the agent first steps. -/

@[expose] public section
namespace X86
variable {π : Type} [DecidableEq π] {p : Profile} {shared : PAddr → Bool}

namespace Ex86

def Agree (shared : PAddr → Bool) (t u : Contents) : Prop :=
  ∀ a, shared a = true → t.get a = u.get a

theorem written_filter {a} (h : shared a = true) (bytes : Bytes) (b) :
    byteAfter a b (bytes.filter (shared ·.1)) = byteAfter a b bytes := by
  induction bytes generalizing b with
  | nil => rfl
  | cons x bytes ih =>
    rw [List.filter_cons]
    split
    · rw [written_cons, written_cons, ih]
    · rw [written_cons, ih, if_neg]
      rintro rfl
      contradiction

theorem Agree.write {t u} (h : Agree shared t u) (bytes : Bytes) :
    Agree shared (t.write (bytes.filter (shared ·.1))) (u.write bytes) := fun a s => by
  rw [Contents.get_write, Contents.get_write, written_filter s, h a s]

theorem Agree.skip {t u} (h : Agree shared t u) {bytes : Bytes} (o : bytes.outside shared = true) :
    Agree shared t (u.write bytes) := fun a s => by
  rw [Contents.get_write, written_outside, h a s]
  intro m
  simp [Bytes.outside, List.any_eq_true.2 ⟨a, m, s⟩] at o

theorem Agree.holds {t u} (h : Agree shared t u) {bytes : Bytes} (k : u.holds bytes = true) :
    t.holds (bytes.filter (shared ·.1)) = true :=
  Contents.holds_iff.2 fun x m =>
    have ⟨m, s⟩ := List.mem_filter.1 m
    (h _ s).trans (Contents.holds_iff.1 k x m)

theorem write_append (t : Contents) (x y : Bytes) : t.write (x ++ y) = (t.write x).write y :=
  List.foldl_append

inductive Image (shared : PAddr → Bool) : BufferEntry → Ex86Entry → Prop
  | write {bytes} : Image shared (.write .plain bytes) (.write (bytes.filter (shared ·.1)))
  | stream {bytes} : Image shared (.write .nonTemporal bytes)
    (.nonTemporal (bytes.filter (shared ·.1)))
  | string {bytes} : Image shared (.write .string bytes) (.string (bytes.filter (shared ·.1)))
  | sfence : Image shared (.fence .sfence) .sfence
  | endString : Image shared (.fence .endString) .endString

theorem Image.total (e : BufferEntry) : e = .fence .mfence ∨ ∃ x, Image shared e x := by
  rcases e with ⟨_ | _ | _, _⟩ | _ | _ | _ <;>
    first | exact .inl rfl | exact .inr ⟨_, by constructor⟩

theorem Image.event {e x} (h : Image shared e x) : e.event.within shared = some x.event := by
  cases h <;> rfl

theorem Image.bytes {e x} (h : Image shared e x) : x.bytes = e.bytes.filter (shared ·.1) := by
  cases h <;> rfl

theorem Image.passes {e x o y} (h : Image shared e x) (k : Image shared o y)
    (ok : e.passes p o = true) : x.passes p y = true := by
  have sub (b : Bytes) {a} (m : a ∈ Bytes.loc (b.filter (shared ·.1))) : a ∈ b.loc :=
    (List.filter_sublist.map _).subset m
  have apart : (!overlap x.bytes.loc y.bytes.loc) = true := by
    rw [h.bytes, k.bytes, overlap_eq_false.2 fun a m m' =>
      BufferEntry.passes_apart ok a (sub _ m) (sub _ m')]
    rfl
  cases h <;> cases k <;> first
    | exact apart | exact Bool.and_eq_true_iff.2 ⟨(Bool.and_eq_true_iff.1 ok).1, apart⟩ | cases ok

abbrev mfence : MemEvent := .fence (.buffered .mfence)

/-- A buffer, the buffer that stands for it, and the events still owed. -/
inductive Tracks (shared : PAddr → Bool) : List BufferEntry → List Ex86Entry → List MemEvent → Prop
  | nil : Tracks shared [] [] []
  | held {e x q b o} (image : Image shared e x) (rest : Tracks shared q b o) :
      Tracks shared (e :: q) (x :: b) o
  | fence {q b o} (rest : Tracks shared q b o) :
      Tracks shared (.fence .mfence :: q) [] (mfence :: (b.map Ex86Entry.event ++ o))

/-- How the reference answers when `e` leaves and `q` remains. -/
inductive Left (p : Profile) (shared : PAddr → Bool) (q : List BufferEntry) :
    BufferEntry → List Ex86Entry → List MemEvent → Prop
  | held {e x b c o} (image : Image shared e x) (ready : b.all (x.passes p) = true)
      (rest : Tracks shared q (b ++ c) o) : Left p shared q e (b ++ x :: c) o
  | fence {b o} (rest : Tracks shared q b o) :
      Left p shared q (.fence .mfence) [] (mfence :: (b.map Ex86Entry.event ++ o))

/-- The same once the reference has buffered what it can. -/
def Lags (shared : PAddr → Bool) (q : List BufferEntry) (b : List Ex86Entry) (o : List MemEvent) :
    Prop :=
  ∃ c rest, Tracks shared q (b ++ c) rest ∧ o = c.map Ex86Entry.event ++ rest

variable {q : List BufferEntry} {b : List Ex86Entry} {o : List MemEvent} {e : BufferEntry}

theorem Lags.start (q : List BufferEntry) :
    Lags shared q [] ((q.map BufferEntry.event).filterMap (·.within shared)) := by
  induction q with
  | nil => exact ⟨[], [], .nil, rfl⟩
  | cons e q ih =>
    obtain ⟨c, o, h, k⟩ := ih
    obtain rfl | ⟨x, image⟩ := Image.total (shared := shared) e
    · exact ⟨[], _, .fence h, congrArg (mfence :: ·) k⟩
    · exact ⟨x :: c, o, .held image h,
        by rw [List.map_cons, List.filterMap_cons, image.event, k]; rfl⟩

theorem Lags.of_events
    (e : b.map Ex86Entry.event ++ o = (q.map BufferEntry.event).filterMap (·.within shared)) :
    Lags shared q b o := by
  induction b generalizing q with
  | nil => exact (show o = _ from e) ▸ .start q
  | cons x b ih =>
    obtain _ | ⟨y, q⟩ := q
    · cases e
    obtain rfl | ⟨z, image⟩ := Image.total (shared := shared) y
    · cases x <;> cases e
    rw [List.map_cons, List.map_cons, List.filterMap_cons, image.event] at e
    obtain ⟨c, r, t, k⟩ := ih (List.cons.inj e).2
    obtain rfl : x = z := by have := (List.cons.inj e).1; cases x <;> cases z <;> cases this <;> rfl
    exact ⟨c, r, .held image t, k⟩

theorem Tracks.events (h : Tracks shared q b o) :
    b.map Ex86Entry.event ++ o = (q.map BufferEntry.event).filterMap (·.within shared) := by
  induction h with
  | nil => rfl
  | held x _ ih => rw [List.map_cons, List.map_cons, List.filterMap_cons, x.event, ← ih]; rfl
  | fence _ ih => exact congrArg (mfence :: ·) ih

theorem Tracks.addFence (h : Tracks shared q b o) :
    Tracks shared (q ++ [.fence .mfence]) b (o ++ [mfence]) := by
  induction h with
  | nil => exact .fence .nil
  | held x _ ih => exact .held x ih
  | fence _ ih => simpa using ih.fence

theorem Tracks.add {x} (h : Tracks shared q b o) (image : Image shared e x) :
    o = [] ∧ Tracks shared (q ++ [e]) (b ++ [x]) o ∨
      Tracks shared (q ++ [e]) b (o ++ [x.event]) := by
  induction h with
  | nil => exact .inl ⟨rfl, .held image .nil⟩
  | held y _ ih => exact ih.imp (fun z => ⟨z.1, .held y z.2⟩) (.held y)
  | fence _ ih =>
    rcases ih with ⟨rfl, ih⟩ | ih <;> exact .inr (by simpa using ih.fence)

theorem Tracks.unfenced {t u} (h : Tracks shared q b o) (free : q.any (·.isFence .mfence) = false)
    (mem : Agree shared t u) : o = [] ∧ Agree shared (t.write (b.flatMap Ex86Entry.bytes))
      ((q.map BufferEntry.bytes).foldl Contents.write u) := by
  induction h generalizing t u with
  | nil => exact ⟨rfl, mem⟩
  | held x _ ih =>
    rw [List.flatMap_cons, write_append, x.bytes]
    exact ih (Bool.or_eq_false_iff.1 free).2 (mem.write _)
  | fence => cases free

theorem Tracks.leave {older newer} (h : Tracks shared (older ++ e :: newer) b o)
    (ready : older.all (e.passes p) = true) : Left p shared (older ++ newer) e b o := by
  induction older generalizing b with
  | nil =>
    cases h with
    | held x h => exact .held (b := []) x rfl h
    | fence h => exact .fence h
  | cons f older ih =>
    have ⟨first, ready⟩ := Bool.and_eq_true_iff.1 ready
    cases h with
    | held y h =>
      cases ih h ready with
      | held x r h =>
        exact .held (b := _ :: _) x (Bool.and_eq_true_iff.2 ⟨x.passes y first, r⟩) (.held y h)
      | fence => cases y <;> cases first
    | fence => rcases e with ⟨_ | _ | _, _⟩ | _ | _ | _ <;> cases first

abbrev History (π : Type) := List (Agent π × MemEvent)
abbrev Owed (π : Type) := Table (Agent π) (List MemEvent)

abbrev Queues (π : Type) := Table (Agent π) (List BufferEntry)

structure Sim (shared : PAddr → Bool) (c : Contents) (Q : Queues π) (s : Ex86 π) (owed : Owed π) :
    Prop where
  mem : Agree shared s.contents c
  queues : ∀ i, Lags shared (Q.get i) (s.buffer.get i) (owed.get i)

/-- From `s`, the reference pays what it owes and serves `seen`. -/
def Finishes (p : Profile) (shared : PAddr → Bool) (final : Memory π) (s : Ex86 π) (owed : Owed π)
    (seen : History π) : Prop :=
  ∃ k last, (ex86Memory p).Trace s k last ∧ Agree shared last.contents final.contents ∧
    (∀ i, ∃ late, eventsOf i k ++ late = owed.get i ++ eventsOf i seen ∧
      (last.buffer.get i).map Ex86Entry.event ++ late =
        (final.buffered i).filterMap (·.within shared)) ∧
    k.filter (·.2.immediate) = seen.filter (·.2.immediate)

variable {m t : Memory π} {s s' : Ex86 π} {owed : Owed π} {i : Agent π} {x : MemEvent}
  {final : Memory π} {seen : History π} {c : Contents} {Q : Queues π}

theorem eventsOf_cons (i j : Agent π) (x) (h : History π) :
    eventsOf j ((i, x) :: h) = if j = i then x :: eventsOf j h else eventsOf j h := by
  by_cases c : j = i
  · simp [eventsOf, c]
  · simp [eventsOf, c, Ne.symm c]

theorem Finishes.now (step : s.Serve i x s') (paid : owed.get i = [])
    (rest : Finishes p shared final s' owed seen) :
    Finishes p shared final s owed ((i, x) :: seen) := by
  obtain ⟨k, last, trace, mem, each, all⟩ := rest
  refine ⟨(i, x) :: k, last, .event step trace, mem, fun j => (each j).imp fun _ => .imp_left ?_,
    by simp only [List.filter_cons, all]⟩
  simp only [eventsOf_cons]
  split <;> simp [*]

theorem Finishes.later (lags : x.immediate = false)
    (rest : Finishes p shared final s (owed.set i (owed.get i ++ [x])) seen) :
    Finishes p shared final s owed ((i, x) :: seen) := by
  obtain ⟨k, last, trace, mem, each, all⟩ := rest
  refine ⟨k, last, trace, mem, fun j => (each j).imp fun _ => .imp_left ?_, by simp [lags, all]⟩
  simp only [eventsOf_cons, Table.get_set']
  split <;> simp [*]

theorem Finishes.pay (step : s.Serve i x s') (lags : x.immediate = false)
    (rest : Finishes p shared final s' (owed.set i o) seen) :
    Finishes p shared final s (owed.set i (x :: o)) seen := by
  obtain ⟨k, last, trace, mem, each, all⟩ := rest
  refine ⟨(i, x) :: k, last, .event step trace, mem, fun j => (each j).imp fun _ => .imp_left ?_,
    by simp [lags, all]⟩
  simp only [eventsOf_cons, Table.get_set']
  split <;> simp [*]

theorem Finishes.refill {mem buffer c}
    (rest : Finishes p shared final ⟨mem, Table.set buffer i (c ++ b)⟩ (owed.set i o) seen) :
    Finishes p shared final ⟨mem, buffer.set i c⟩ (owed.set i (b.map Ex86Entry.event ++ o))
      seen := by
  induction b generalizing c with
  | nil => simpa using rest
  | cons y b ih =>
    refine .pay (.enqueue y) (by cases y <;> rfl) ?_
    simp only [Table.get_set_self, Table.set_set]
    exact ih (by simpa using rest)

theorem Sim.set {d c'} (h : Sim shared c Q s owed) (mem : Agree shared d c')
    (queue : Tracks shared q b o) :
    Sim shared c' (Q.set i q) ⟨d, s.buffer.set i b⟩ (owed.set i o) := by
  refine ⟨mem, fun j => ?_⟩
  simp only [Table.get_set']
  split
  · exact ⟨[], _, by rwa [List.append_nil], rfl⟩
  · exact h.queues j

omit [DecidableEq π] in
theorem Sim.drained (h : Sim shared c Q s owed) (d : Q.get i = []) :
    s.buffer.get i = [] ∧ owed.get i = [] := by
  obtain ⟨b, o, k, e⟩ := d ▸ h.queues i
  generalize z : s.buffer.get i ++ b = y at k
  cases k
