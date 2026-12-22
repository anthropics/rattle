



































































          ⟨s.contents, s.buffer.set i (s.buffer.get i ++ [y])⟩ :=
        ((Table.get_set_self ..).trans (none ▸ rfl)) rfl) ?_, last⟩
        (entry_passes streams ready) allowed rfl) trace, last⟩
        (entry_passes streams ready)) trace, last⟩
        (f := (m.land i.isProcessor (entry y).bytes).prefetched) List.map_append.symm)
        (final.buffered i).filterMap (·.within shared)) ∧
        (Finishes.refill (c := []) (rest _ _ (h.set h.mem l)))
        (ih ⟨congrArg (Contents.write · _) same.mem, same.queues⟩)
        (∃ u, (x86Memory p).Trace t h u ∧ Same u s') →
        by rw [List.map_cons, List.filterMap_cons, image.event, k]; rfl⟩
        by simpa only [← ho, Table.set_get] using z⟩
        exact .held (b := _ :: _) x (Bool.and_eq_true_iff.2 ⟨x.passes y first, r⟩) (.held y h)
        ih (m := m.land i.isProcessor y) ⟨congrArg (Contents.write · _) same.mem, same.queues⟩
        rwa [newBytes, List.filter_map] at this
        rwa [oldBytes, List.filter_map] at this
        same.mem ▸ same.set (by simp [same.queues])
        ∃ u, (x86Memory p).Trace m ((i, x) :: h) u ∧ Same u s' :=
        ⟨u, .silent (Memory.Internal.propagate (i := i) [] (.fence .mfence) []
      ((q.map BufferEntry.bytes).foldl Contents.write u) := by
      (by rw [List.append_nil, others step]; exact ih out)
      (last.buffer.get i).map Ex86Entry.event ++ late =
      (rest : Rest p shared final m.contents (Q.set i ((m.enqueue i e).buffer.get i)) seen) :=
      (rest : Tracks shared q (b ++ c) o) : Left p shared q e (b ++ x :: c) o
      BufferEntry.passes_apart ok a (sub _ m) (sub _ m')]
      cases ih h ready with
      cases image <;> cases string
      cases y <;> first | exact next (.store ..) (ih k) | exact next (.buffered _) (ih k)
      contradiction
      exact next (.rmw .lock _ (drained empty) (same.mem ▸ current))
      exact trace
      exact ⟨_, _, .silent (Internal.propagate _ _ _ hb r) trace,
      exact ⟨_, _, .silent (Internal.repeatStore _ _ _ hb r allowed) trace, z⟩
      exact ⟨t, .silent (i := i) (.propagate _ _ (newer.map entry) (by simp [same.queues, held])
      exact ⟨t, .silent (i := i) (.repeatStore _ _ (newer.map entry) (by simp [same.queues, held])
      fun y k _ => Contents.holds_iff.1 (m.seenBy_eq i ▸ current :) y k⟩
      fun ⟨u, trace, last⟩ => ⟨u, .event served trace, last⟩
      have := Finishes.pay (.mfence (Table.get_set_self ..)) rfl
      have k {f} : Same ⟨m.contents, m.buffer.set i (m.buffer.get i ++ [entry y]), f⟩
      have none := Memory.drained_iff.1 (drained empty)
      have ⟨a, b⟩ := h.drained (empty ready)
      intro s owed h
      Left p shared q (.fence .mfence) [] (mfence :: (b.map Ex86Entry.event ++ o))
      Memory.drained_iff.2 (by rw [same.queues, empty]; rfl)
      obtain ⟨_, _, trace, z⟩ := rest _ _ (h.set (image.bytes ▸ h.mem.write _ :) l)
      obtain ⟨_, _, trace, z⟩ := rest ⟨_, _⟩ _ ⟨h.mem.write _, h.queues⟩
      obtain ⟨t, trace, last⟩ :=
      obtain ⟨t, trace, last⟩ := ih (same.set
      obtain ⟨u, trace, last⟩ := ih (m := m.land i.isProcessor []) ⟨same.mem, same.queues⟩
      refine .now (.rmw _ a ?_) b (kept rest _ _ ⟨?_, h.queues⟩)
      refine next (.buffered _)
      refine next (.load _ (by simp [Memory.canLoad, free, mixes]) ?_) (ih same)
      Rest p shared final c Q seen := by rwa [same, Table.set_get] at rest
      rintro rfl
      rw [Table.set_set, ← none, Table.set_get]
      rw [← same.mem, ← entry_bytes] at trace
      rwa [Memory.seenBy_eq, Memory.pending, same.queues, write_all, same.mem]
      seen := by
      show Lts.Trace _ (Memory.mk _ ((m.buffer.set i _).set i []) _) _ _
      simpa only [← ho, ← hb, Table.set_get] using this
      t.write (b.flatMap Ex86Entry.bytes) := by
      Tracks shared (.fence .mfence :: q) [] (mfence :: (b.map Ex86Entry.event ++ o))
      Tracks shared (e :: q) (x :: b) o
      Tracks shared (q ++ [e]) b (o ++ [x.event]) := by
      | fence => cases y <;> cases first
      | held x r h =>
      · have := h.mem.holds current
      · have := h.mem.write (newBytes changes)
    ((b.map entry).map BufferEntry.bytes).foldl Contents.write t =
    ((q.map BufferEntry.bytes).foldl Contents.write c).get y.1 = y.2
    (.nonTemporal (bytes.filter (shared ·.1)))
    (e : b.map Ex86Entry.event ++ o = (q.map BufferEntry.event).filterMap (·.within shared)) :
    (Ex86.covers mixes streams trace (Ex86.same_iff.2 start)).imp fun _ => .imp_right Ex86.same_iff.1⟩
    (h _ s).trans (Contents.holds_iff.1 k x m)
    (idle m.contents).Trails shared m fun i => (m.buffered i).filterMap (·.within shared) :=
    (List.filter_sublist.map _).subset m
    (mem : Agree shared t u) : o = [] ∧ Agree shared (t.write (b.flatMap Ex86Entry.bytes))
    (ok : e.passes p o = true) : x.passes p y = true := by
    (out : h.all (·.2.foreign.outside shared)) :
    (queue : Tracks shared q b o) :
    (ready : b.all (y.passes p) = true) : (b.map entry).all ((entry y).passes p) = true := by
    (ready : older.all (e.passes p) = true) : Left p shared (older ++ newer) e b o := by
    (rest : Finishes p shared final s (owed.set i (owed.get i ++ [x])) seen) :
    (rest : Finishes p shared final s' (owed.set i o) seen) :
    (rest : Finishes p shared final s' owed seen) :
    (rest : Finishes p shared final ⟨mem, Table.set buffer i (c ++ b)⟩ (owed.set i o) seen) :
    (rest : Rest p shared final (c.write bytes) Q seen) : Rest p shared final c Q seen :=
    (rest : Rest p shared final c Q seen) :
    (rest : Rest p shared final c Q seen) :
    (rest : Rest p shared final t.contents (Q.set i (t.buffer.get i ++ q)) seen) :
    (rest : Rest p shared final t.contents (Q.set i (t.buffer.get i)) seen) :
    (same : m.buffer.get i = Q.get i)
    (same : Same m s) : ∃ t, (x86Memory p).Trace m h t ∧ Same t s' := by
    (seen : History π) : Prop :=
    (seen : History π) : Prop :=
    (streams : p.allows .nonTemporalStoresReorder = true) (trace : (ex86Memory p).Trace s h s')
    (view _ s).trans (sees.2 y z s))) paid (rest _ _ h)
    (∀ i, ∃ late, eventsOf i k ++ late = owed.get i ++ eventsOf i seen ∧
    Agree shared (t.write (bytes.filter (shared ·.1))) (u.write bytes) := fun a s => by
    Agree shared t (u.write bytes) := fun a s => by
    b.map Ex86Entry.event ++ o = (q.map BufferEntry.event).filterMap (·.within shared) := by
    BufferEntry → List Ex86Entry → List MemEvent → Prop
    by simp [lags, all]⟩
    by simp only [List.filter_cons, all]⟩
    byteAfter a b (bytes.filter (shared ·.1)) = byteAfter a b bytes := by
    cases h with
    cases h with
    cases k.leave ready with
    cases k.leave ready with
    cases step with
    cases step with
    cases who with
    cases x <;> cases y <;> cases h <;> rfl
    eventsOf j ((i, x) :: h) = if j = i then x :: eventsOf j h else eventsOf j h := by
    Ex86Follows p shared m final h := fun s owed trails =>
    exact .internal step (List.append_nil _).symm
    exact .later rfl (by rwa [Table.set_get] at this)
    exact .serve step out.1 rfl (by rw [others step]; exact ih out.2)
    exact fun _ _ h => have ⟨a, b⟩ := h.drained (empty ready); .now (.drain a) b (kept rest _ _ h)
    exact ih (Bool.or_eq_false_iff.1 free).2 (mem.write _)
    exact ih (by simpa using rest)
    exact k.events⟩, rfl⟩
    exact ⟨c, r, .held image t, k⟩
    exact ⟨show m.fenced i = false by simpa using (Bool.and_eq_true_iff.1 ready).1,
    false := by
    Finishes p shared final s (owed.set i (x :: o)) seen := by
    Finishes p shared final s owed ((i, x) :: seen) := by
    Finishes p shared final s owed ((i, x) :: seen) := by
    Finishes p shared final ⟨mem, buffer.set i c⟩ (owed.set i (b.map Ex86Entry.event ++ o))
    first | exact .inl rfl | exact .inr ⟨_, by constructor⟩
    first | exact Bool.and_eq_true_iff.2 ⟨streams, this⟩ | exact this
    first | exact Table.set_get .. | exact congrArg _ (Table.get_set_self ..)
    fun i => (c i).choose_spec.1, d⟩
    have drained (empty : s.buffer.get i = []) : m.drained i = true :=
    have free : m.fenced i = false := by rw [Memory.fenced, same.queues, unfenced]
    have next {x t s'} (served : m.Serve p i x t) {h} :
    have ⟨first, ready⟩ := Bool.and_eq_true_iff.1 ready
    have ⟨m, s⟩ := List.mem_filter.1 m
    have ⟨z, s⟩ := List.mem_filter.1 z
    k.filter (·.2.immediate) = seen.filter (·.2.immediate)
    Lags shared q [] ((q.map BufferEntry.event).filterMap (·.within shared)) := by
    Lags shared q b o := by
    List.singleton_append]
    m.buffer.set i (t.buffer.get i) = t.buffer := by
    o = [] ∧ Tracks shared (q ++ [e]) (b ++ [x]) o ∨
    obtain _ | ⟨y, q⟩ := q
    obtain rfl : x = z := by have := (List.cons.inj e).1; cases x <;> cases z <;> cases this <;> rfl
    obtain rfl | ⟨x, image⟩ := Image.total (shared := shared) e
    obtain rfl | ⟨z, image⟩ := Image.total (shared := shared) y
    obtain ⟨_, _, k, e⟩ := h.queues i
    obtain ⟨c, o, h, k⟩ := ih
    obtain ⟨c, r, t, k⟩ := ih (List.cons.inj e).2
    Prop :=
    Prop where
    rcases ih with ⟨rfl, ih⟩ | ih <;> exact .inr (by simpa using ih.fence)
    refine .pay (.enqueue y) (by cases y <;> rfl) ?_
    Rest p shared final c Q ((i, .fence .lfence) :: seen) :=
    Rest p shared final c Q (cut shared [(i, .load bytes)] ++ seen) := .paid i fun _ _ h k =>
    Rest p shared final c Q (cut shared [(i, e.event)] ++ seen) := .paid i fun s owed h k => by
    Rest p shared final c Q seen := fun s owed h => by
    Rest p shared final m.contents Q (cut shared [(i, x)] ++ seen) := by
    Rest p shared final m.contents Q seen := .paid i fun s owed h k => by
    Rest p shared t m.contents m.buffer (cut shared h) := by
    Rest.enqueue (e := e) (same ▸ (Table.get_set_self .. : (m.enqueue i e).buffer.get i = _) ▸ rest)
    rfl
    rw [e, ← List.append_assoc, ← List.map_append]
    rw [h.bytes, k.bytes, overlap_eq_false.2 fun a m m' =>
    rw [List.all_cons, Bool.and_eq_true] at out
    rw [List.filter_cons]
    rw [List.flatMap_cons, write_append, x.bytes]
    rw [List.map_cons, List.map_cons, List.filterMap_cons, image.event] at e
    rw [Memory.land, Memory.overwrite, ← more, Table.set_get] at rest
    rw [Memory.setBuffer, Table.get_set_self, List.append_assoc] at rest
    rw [more, queue, List.append_assoc] at k
    rw [more, queue, List.append_assoc] at k
    rw [← List.singleton_append, cut, List.filterMap_append]
    s.buffer.get i = [] ∧ owed.get i = [] := by
    Same ⟨c, m.buffer.set i q, f⟩ ⟨c, s.buffer.set i b⟩ := by
    Sees shared m.contents (m.buffer.get i) bytes := by
    Sim shared c' (Q.set i q) ⟨d, s.buffer.set i b⟩ (owed.set i o) := by
    simp only [Table.get_set_self, Table.set_set]
    split
    t.holds (bytes.filter (shared ·.1)) = true :=
    Tracks shared (q ++ [.fence .mfence]) b (o ++ [mfence]) := by
    Tracks shared (Q.get i) (s.buffer.get i) (owed.get i) → Finishes p shared final s owed seen) :
    | drain empty => exact next (.drain (drained empty)) (ih same)
    | enqueue y =>
    | exact apart | exact Bool.and_eq_true_iff.2 ⟨(Bool.and_eq_true_iff.1 ok).1, apart⟩ | cases ok
    | fence => cases string
    | fence => rcases e with ⟨_ | _ | _, _⟩ | _ | _ | _ <;> cases first
    | fence h => exact .fence h
    | fence l =>
    | held image r =>
    | held image r l =>
    | held x h => exact .held (b := []) x rfl h
    | held y h =>
    | implicit => exact (kept rest).skip out
    | lfence => exact next (.lfence free) (ih same)
    | load _ current =>
    | lock =>
    | mfence empty =>
    | propagate older y newer held ready =>
    | repeatStore older y newer held ready allowed =>
    | rmw _ empty current =>
    · cases e
    · cases x <;> cases e
    · exact ⟨[], _, .fence h, congrArg (mfence :: ·) k⟩
    · exact ⟨x :: c, o, .held image h,
    · rw [written_cons, ih, if_neg]
    · rw [written_cons, written_cons, ih]
  .now (.load _ (Contents.holds_iff.2 fun y z =>
  .paid i fun _ _ h k => .now .lfence (k.unfenced free h.mem).1 (rest _ _ h)
  by_cases c : j = i
  cases e <;> cases step <;>
  cases h <;> cases k <;> first
  cases h <;> rfl
  cases h <;> rfl
  cases k
  cases step with
  cases step with
  cases step with
  cases y <;> cases z <;>
  Contents.holds_iff.2 fun x m =>
  fun _ _ h => rest _ _ ⟨h.mem.skip out, h.queues⟩
  generalize hb : s.buffer.get i = b, ho : owed.get i = o at k
  generalize z : s.buffer.get i ++ b = y at k
  h.filterMap fun x => (x.2.within shared).map fun e => (x.1, e)
  have := List.all_eq_true.1 ready z hz
  have apart : (!overlap x.bytes.loc y.bytes.loc) = true := by
  have empty (d : m.drained i = true) := same ▸ Memory.drained_iff.1 d
  have event (y) : (entry y).event = y.event := by cases y <;> rfl
  have grown {e}
  have kept {c} (rest : Rest p shared final c (Q.set i (m.buffer.get i)) seen) :
  have now := h.set (i := i) h.mem k
  have one {x y : BufferEntry} (h : x.event = y.event) : x = y := by
  have sub (b : Bytes) {a} (m : a ∈ Bytes.loc (b.filter (shared ·.1))) : a ∈ b.loc :=
  have ⟨k, t, a, b, c, d⟩ := rest s (.ofFn owed) ⟨trails.1, fun i => .of_events (trails.2 i)⟩
  have ⟨paid, view⟩ := k.unfenced sees.1 h.mem
  induction b generalizing c with
  induction b generalizing q with
  induction b generalizing t with
  induction b with
  induction bytes generalizing b with
  induction h generalizing t u with
  induction h with
  induction h with
  induction h with
  induction older generalizing b with
  induction q with
  induction trace generalizing m with
  induction trace with
  intro m
  List.foldl_append
  mem : Agree shared s.contents c
  mem : m.contents = s.contents
  obtain rfl | ⟨y, image⟩ := Image.total (shared := shared) e
  obtain ⟨b, o, k, e⟩ := d ▸ h.queues i
  obtain ⟨b, o, k, e⟩ := h.queues i
  obtain ⟨k, last, trace, mem, each, all⟩ := rest
  obtain ⟨k, last, trace, mem, each, all⟩ := rest
  obtain ⟨k, last, trace, mem, each, all⟩ := rest
  q.any (·.isFence .mfence) = false ∧ ∀ y ∈ bytes, shared y.1 = true →
  queues : ∀ i, Lags shared (Q.get i) (s.buffer.get i) (owed.get i)
  queues : ∀ i, m.buffer.get i = (s.buffer.get i).map entry
  rcases e with ⟨_ | _ | _, _⟩ | _ | _ | _ <;>
  rcases k.add image with ⟨paid, k⟩ | k
  refine List.all_eq_true.2 fun z hz => ?_
  refine ⟨(i, x) :: k, last, .event step trace, mem, fun j => (each j).imp fun _ => .imp_left ?_,
  refine ⟨(i, x) :: k, last, .event step trace, mem, fun j => (each j).imp fun _ => .imp_left ?_,
  refine ⟨fun h => ⟨h.1, fun i => ?_⟩, fun h => ⟨h.1, fun i => ?_⟩⟩
  refine ⟨k, last, trace, mem, fun j => (each j).imp fun _ => .imp_left ?_, by simp [lags, all]⟩
  refine ⟨mem, fun j => ?_⟩
  refine ⟨rfl, fun j => ?_⟩
  rw [Contents.get_write, Contents.get_write, written_filter s, h a s]
  rw [Contents.get_write, written_outside, h a s]
  rw [List.all_map]
  rw [show cut shared [(i, e.event)] = [(i, y.event)] by simp [cut, image.event],
  rw [Table.set_get] at now
  simp [Bytes.outside, List.any_eq_true.2 ⟨a, m, s⟩] at o
  simp only [eventsOf_cons, Table.get_set']
  simp only [eventsOf_cons, Table.get_set']
  simp only [eventsOf_cons]
  simp only [Table.get_set']
  simp only [Table.get_set']
  simp_all
  simpa only [← e, Table.set_get] using (rest _ _ now (by simpa only [Table.get_set_self])).refill
  split
  split
  split <;> simp [*]
  split <;> simp [*]
  split <;> simp [*]
  {final : Memory π} {seen : History π} {c : Contents} {Q : Queues π}
  | .endString => .fence .endString
  | .nonTemporal bytes => .write .nonTemporal bytes
  | .sfence => .fence .sfence
  | .string bytes => .write .string bytes
  | .write bytes => .write .plain bytes
  | @event s _ _ i _ _ step _ ih =>
  | @silent _ _ _ i _ step _ ih =>
  | _ => exact kept rest
  | cons e q ih =>
  | cons f older ih =>
  | cons x b ih =>
  | cons x bytes ih =>
  | cons y _ ih => cases y <;> exact ih
  | cons y _ ih => rw [List.flatMap_cons, write_append, ← entry_bytes]; exact ih _
  | cons y b ih =>
  | drain ready =>
  | endString : Image shared (.fence .endString) .endString
  | event step _ ih =>
  | fence => cases free
  | fence _ ih =>
  | fence _ ih => exact congrArg (mfence :: ·) ih
  | fence _ ih => simpa using ih.fence
  | fence {b o} (rest : Tracks shared q b o) :
  | fence {q b o} (rest : Tracks shared q b o) :
  | held x _ ih =>
  | held x _ ih => exact .held x ih
  | held x _ ih => rw [List.map_cons, List.map_cons, List.filterMap_cons, x.event, ← ih]; rfl
  | held y _ ih => exact ih.imp (fun z => ⟨z.1, .held y z.2⟩) (.held y)
  | held {e x b c o} (image : Image shared e x) (ready : b.all (x.passes p) = true)
  | held {e x q b o} (image : Image shared e x) (rest : Tracks shared q b o) :
  | lfence ready => exact (kept rest).lfence (same ▸ ready)
  | load _ ready current =>
  | load _ ready current => exact (kept rest).load (same ▸ Sees.served (.load _ ready current))
  | nil : Tracks shared [] [] []
  | nil =>
  | nil => exact (show o = _ from e) ▸ .start q
  | nil => exact .fence .nil
  | nil => exact .inl ⟨rfl, .held image .nil⟩
  | nil => exact .nil
  | nil => exact ⟨[], [], .nil, rfl⟩
  | nil => exact ⟨m, .nil, same⟩
  | nil => exact ⟨rfl, mem⟩
  | nil => rfl
  | nil => rfl
  | nil => rfl
  | nil => rfl
  | nil => simpa using rest
  | propagate _ _ _ queue ready =>
  | repeatStore _ _ _ queue ready allowed string =>
  | rmw who changes ready current =>
  | sfence : Image shared (.fence .sfence) .sfence
  | silent step _ ih =>
  | store | buffered => exact grown rest
  | stream {bytes} : Image shared (.write .nonTemporal bytes)
  | string {bytes} : Image shared (.write .string bytes) (.string (bytes.filter (shared ·.1)))
  | walkUpdate => exact (kept rest).skip out
  | write {bytes} : Image shared (.write .plain bytes) (.write (bytes.filter (shared ·.1)))
  · exact (List.map_inj_right fun _ _ => one).1 ((h.2 i).trans (by simp [event]))
  · exact .later (by cases y <;> rfl) (by simpa only [Table.set_get] using rest _ _ (h.set h.mem k))
  · exact .now (.enqueue y) paid (by simpa only [Table.set_get] using rest _ _ (h.set h.mem k))
  · exact h.queues j
  · exact h.queues j
  · exact queue
  · exact ⟨[], _, by rwa [List.append_nil], rfl⟩
  · have := rest _ _ (h.set h.mem k.addFence)
  · simp [eventsOf, c, Ne.symm c]
  · simp [eventsOf, c]
  · simp [Memory.buffered, h.2, event]
  ∀ a, shared a = true → t.get a = u.get a
  ∀ s owed, Sim shared c Q s owed → Finishes p shared final s owed seen
  ∃ c rest, Tracks shared q (b ++ c) rest ∧ o = c.map Ex86Entry.event ++ rest
  ∃ k last, (ex86Memory p).Trace s k last ∧ Agree shared last.contents final.contents ∧
  ⟨[], s, .nil, h.mem, fun i => ⟨owed.get i, (List.append_nil _).symm, by
  ⟨fun _ _ => rfl, fun _ => rfl⟩
  ⟨fun _ _ trace out => (Ex86.Rest.trace trace out).follows, fun _ _ mixes streams start trace =>
  ⟨k, t, fun i => (c i).choose, a, ⟨b, fun i => (c i).choose_spec.2⟩,
-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-! Memory and the reference simulate each other. The reference cannot buffer an MFENCE, so it owes
/-! The other direction. -/
/-- A buffer, the buffer that stands for it, and the events still owed. -/
/-- A load through `q` may give these bytes. -/
/-- From `s`, the reference pays what it owes and serves `seen`. -/
/-- How the reference answers when `e` leaves and `q` remains. -/
/-- The same once the reference has buffered what it can. -/
/-- What the rest of a run gives, from these contents and buffers. -/
@[expose] public section
abbrev History (π : Type) := List (Agent π × MemEvent)
abbrev mfence : MemEvent := .fence (.buffered .mfence)
abbrev Owed (π : Type) := Table (Agent π) (List MemEvent)
abbrev Queues (π : Type) := Table (Agent π) (List BufferEntry)
def Agree (shared : PAddr → Bool) (t u : Contents) : Prop :=
def cut (shared : PAddr → Bool) (h : History π) : History π :=
def entry : Ex86Entry → BufferEntry
def Finishes (p : Profile) (shared : PAddr → Bool) (final : Memory π) (s : Ex86 π) (owed : Owed π)
def Lags (shared : PAddr → Bool) (q : List BufferEntry) (b : List Ex86Entry) (o : List MemEvent) :
def Rest (p : Profile) (shared : PAddr → Bool) (final : Memory π) (c : Contents) (Q : Queues π)
def Sees (shared : PAddr → Bool) (c : Contents) (q : List BufferEntry) (bytes : Bytes) : Prop :=
end Ex86
end X86
inductive Image (shared : PAddr → Bool) : BufferEntry → Ex86Entry → Prop
inductive Left (p : Profile) (shared : PAddr → Bool) (q : List BufferEntry) :
inductive Tracks (shared : PAddr → Bool) : List BufferEntry → List Ex86Entry → List MemEvent → Prop
module
namespace Ex86
namespace X86
omit [DecidableEq π] in
omit [DecidableEq π] in
omit [DecidableEq π] in
public import X86.Proofs.Bytes
public import X86.Theory.Theorems
start until the agent first steps. -/
structure Same (m : Memory π) (s : Ex86 π) : Prop where
structure Sim (shared : PAddr → Bool) (c : Contents) (Q : Queues π) (s : Ex86 π) (owed : Owed π) :
that event, and those buffered behind it, until the fence leaves. It owes what was buffered at the
theorem Agree.holds {t u} (h : Agree shared t u) {bytes : Bytes} (k : u.holds bytes = true) :
theorem Agree.skip {t u} (h : Agree shared t u) {bytes : Bytes} (o : bytes.outside shared = true) :
theorem Agree.write {t u} (h : Agree shared t u) (bytes : Bytes) :
theorem covers {h} (mixes : p.allows .partialForwarding = true)
theorem entry_bytes (y : Ex86Entry) : (entry y).bytes = y.bytes := by cases y <;> rfl
theorem entry_passes {y} (streams : p.allows .nonTemporalStoresReorder = true)
theorem eventsOf_cons (i j : Agent π) (x) (h : History π) :
theorem Finishes.later (lags : x.immediate = false)
theorem Finishes.now (step : s.Serve i x s') (paid : owed.get i = [])
theorem Finishes.pay (step : s.Serve i x s') (lags : x.immediate = false)
theorem Finishes.refill {mem buffer c}
theorem Image.bytes {e x} (h : Image shared e x) : x.bytes = e.bytes.filter (shared ·.1) := by
theorem Image.event {e x} (h : Image shared e x) : e.event.within shared = some x.event := by
theorem Image.passes {e x o y} (h : Image shared e x) (k : Image shared o y)
theorem Image.total (e : BufferEntry) : e = .fence .mfence ∨ ∃ x, Image shared e x := by
theorem Lags.of_events
theorem Lags.start (q : List BufferEntry) :
theorem memoryIsEx86 : Theorems.MemoryIsEx86 := fun _ _ _ _ _ =>
theorem others {e} (step : x86Memory p m (i, e) t) :
theorem Rest.enqueue (rest : Rest p shared final c (Q.set i (Q.get i ++ [e])) seen) :
theorem Rest.follows {h} (rest : Rest p shared final m.contents m.buffer (cut shared h)) :
theorem Rest.internal (step : m.Internal p i t) (more : Q.get i = m.buffer.get i ++ q)
theorem Rest.lfence (free : (Q.get i).any (·.isFence .mfence) = false)
theorem Rest.load {bytes} (sees : Sees shared c (Q.get i) bytes)
theorem Rest.nil : Rest p shared final final.contents final.buffer [] := fun s owed h =>
theorem Rest.paid (i) (rest : ∀ s owed, Sim shared c Q s owed →
theorem Rest.serve {q} (step : m.Serve q i x t) (out : x.foreign.outside shared = true)
theorem Rest.skip {bytes : Bytes} (out : bytes.outside shared = true)
theorem Rest.trace {h} (trace : (x86Memory p).Trace m h t)
theorem Same.set {f} (h : Same m s) (queue : q = b.map entry) :
theorem same_iff : Same m s ↔ m.Mirrors s := by
theorem Sees.served {bytes} (step : m.Serve p i (.load bytes) t) :
theorem Sim.drained (h : Sim shared c Q s owed) (d : Q.get i = []) :
theorem Sim.set {d c'} (h : Sim shared c Q s owed) (mem : Agree shared d c')
theorem Tracks.add {x} (h : Tracks shared q b o) (image : Image shared e x) :
theorem Tracks.addFence (h : Tracks shared q b o) :
theorem Tracks.events (h : Tracks shared q b o) :
theorem Tracks.leave {older newer} (h : Tracks shared (older ++ e :: newer) b o)
theorem Tracks.unfenced {t u} (h : Tracks shared q b o) (free : q.any (·.isFence .mfence) = false)
theorem Trails.idle :
theorem unfenced (b : List Ex86Entry) : (b.map entry).any (BufferEntry.isFence .mfence) =
theorem write_all (b : List Ex86Entry) (t : Contents) :
theorem write_append (t : Contents) (x y : Bytes) : t.write (x ++ y) = (t.write x).write y :=
theorem written_filter {a} (h : shared a = true) (bytes : Bytes) (b) :
variable {m t : Memory π} {s s' : Ex86 π} {owed : Owed π} {i : Agent π} {x : MemEvent}
variable {q : List BufferEntry} {b : List Ex86Entry} {o : List MemEvent} {e : BufferEntry}
variable {π : Type} [DecidableEq π] {p : Profile} {shared : PAddr → Bool}
