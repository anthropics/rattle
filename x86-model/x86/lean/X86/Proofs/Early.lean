-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
module

public import X86.Proofs.GuestPaging
public import X86.Proofs.Ex86

/-! Going back through a run, the events of a processor up to its last use of bytes that it already
holds are set aside. The reference makes them when the bytes are read. -/

@[expose] public section
namespace X86
open Ex86
variable {n : Nat} {p : Profile} {shared : PAddr → Bool}

namespace Reordered
variable {α : Type} {ok : α → α → Bool} {xs ys a b : List α} {x : α}

theorem cons (h : Reordered ok xs ys) : Reordered ok (x :: xs) (x :: ys) := by
  induction h with
  | same => exact .same
  | swap _ _ _ _ _ k ih => exact .swap (_ :: _) _ _ _ ih k

theorem move (h : Reordered ok xs (a ++ x :: (ys ++ b))) (k : ∀ y ∈ ys, ok y x = true) :
    Reordered ok xs (a ++ (ys ++ x :: b)) := by
  induction ys generalizing a with
  | nil => exact h
  | cons y ys ih =>
    have := ih (a := a ++ [y]) (by simpa using h.swap _ _ _ _ (k y (.head _)))
      fun z m => k z (.tail _ m)
    simpa using this

theorem sort {β : Type} {f : β → α} {c : β → Bool} {P : List β}
    (k : ∀ y ∈ P, ∀ z, c y = false → c z = true → ok (f y) (f z) = true)
    (h : Reordered ok xs (a ++ (P.map f ++ b))) :
    Reordered ok xs (a ++ ((P.filter (!c ·)).map f ++ ((P.filter c).map f ++ b))) := by
  induction P generalizing a with
  | nil => exact h
  | cons z P ih =>
    have := ih (a := a ++ [f z]) (fun y m => k y (.tail _ m)) (by simpa using h)
    rw [List.append_assoc, List.singleton_append] at this
    cases e : c z
    · simpa [e] using this
    · simpa [e] using this.move (List.forall_mem_map.2 fun y m =>
        k y (.tail _ (List.mem_filter.1 m).1) z (by simpa using (List.mem_filter.1 m).2) e)

end Reordered

namespace EarlyRead

def entries : MemEvent → List BufferEntry
  | .store kind bytes => [.write kind bytes]
  | .fence (.buffered m) => [.fence m]
  | _ => []

def passed : MemEvent → Bool
  | .fence .drain | .fence (.buffered .mfence) => false
  | .store _ _ | .fence _ => true
  | _ => false

def after (e : MemEvent) (bytes : Bytes) : Bytes :=
  bytes.map fun y => (y.1, ((entries e).map BufferEntry.bytes).foldl (byteAfter y.1) y.2)

inductive Takes (bytes : Bytes) : MemEvent → Prop
  | load : Takes bytes (.load bytes)
  | fetch {loc v} : Takes bytes (.fetch loc v)

/-- Events to come, while some of these bytes are held. -/
inductive Uses : List Bytes → List MemEvent → Prop
  | nil {rs} : Uses rs []
  | take {r rs e es} (takes : Takes r e) (rest : Uses rs es) : Uses (r :: rs) (e :: es)
  | pass {r rs e es} (ok : passed e = true) (rest : Uses ((r :: rs).map (after e)) es) :
      Uses (r :: rs) (e :: es)
  | skip {r rs loc v es} (rest : Uses (r :: rs) es) : Uses (r :: rs) (.fetch loc v :: es)

/-! What one step of a processor does to the bytes it holds. -/

def loaded (rs : List EarlyRead) : List Bytes := (rs.filter (!·.code)).map (·.bytes)

def reads (x : Option ReadAhead) : List Bytes := (x.map (loaded ·.reads)).getD []

def Clean (shared : PAddr → Bool) (x : Option ReadAhead) : Prop :=
  ∀ y ∈ x, ∀ a ∈ y.marked, shared a.addr = false

/-- The step asks nothing and leaves the buffers alone. -/
def quiet : ProcessorEvent → Bool
  | .speculative (.load _) | .speculative (.rmw .implicit _) => true
  | .memory e | .speculative e | .early e => !e.isData
  | _ => true

inductive Effect (shared : PAddr → Bool) : List Bytes → ProcessorEvent → List Bytes → Prop
  | drop {rs e} (ok : quiet e = true) : Effect shared rs e []
  | keep {rs e} (ok : quiet e = true) (free : e.blocks = false) : Effect shared rs e rs
  | ask {rs e} : Effect shared rs (.memory e) []
  | pass {r rs e} (ok : passed e = true) :
      Effect shared (r :: rs) (.memory e) ((r :: rs).map (after e))
  | take {r rs e} (takes : Takes r e) : Effect shared (r :: rs) (.early e) rs
  | skip {r rs loc v} : Effect shared (r :: rs) (.early (.fetch loc v)) (r :: rs)
  | read {rs b y} (same : ∀ z ∈ y, shared z.1 = true → z ∈ b) :
      Effect shared rs (.speculative (.load b)) (rs ++ [y])

variable {c : Contents} {q : List BufferEntry} {y : Bytes} {e : MemEvent} {rs : List Bytes}
  {es : List MemEvent}

theorem sees (h : Sees shared c q y) (ok : passed e = true) :
    Sees shared c (q ++ entries e) (after e y) := by
  refine ⟨?_, List.forall_mem_map.2 fun z m s => ?_⟩
  · rw [List.any_append, h.1]
    rcases e with _ | _ | _ | ⟨(_ | _ | _) | _ | _ | _⟩ | _ | _ | _ | _ <;> first | rfl | cases ok
  · rw [List.map_append, List.foldl_append, ← h.2 z m s]
    exact (List.foldl_hom (fun t : Contents => t.get z.1) fun t b => (t.get_write b _).symm).symm

theorem Uses.split (h : Uses (rs ++ [y]) es) (k : Sees shared c q y) : ∃ a b z, es = a ++ b ∧
    Uses rs a ∧ Uses [z] b ∧ Sees shared c (q ++ a.flatMap entries) z := by
  induction es generalizing rs q y with
  | nil => exact ⟨[], [], y, rfl, .nil, .nil, by simpa using k⟩
  | cons e es ih =>
    cases rs with
    | nil => exact ⟨[], _, y, rfl, .nil, h, by simpa using k⟩
    | cons r rs =>
      cases h with
      | take t h =>
        obtain ⟨a, b, z, rfl, u, v, w⟩ := ih h k
        exact ⟨e :: a, b, z, rfl, .take t u, v, by cases t <;> exact w⟩
      | pass ok h =>
        obtain ⟨a, b, z, rfl, u, v, w⟩ :=
          ih (rs := (r :: rs).map (after e)) (by simpa using h) (sees k ok)
        exact ⟨e :: a, b, z, rfl, .pass ok u, v, by simpa using w⟩
      | skip h =>
        obtain ⟨a, b, z, rfl, u, v, w⟩ := ih (rs := r :: rs) h k
        exact ⟨_ :: a, b, z, rfl, .skip u, v, w⟩

def event : MemEvent → ProcessorEvent
  | .store kind bytes => .memory (.store kind bytes)
  | .fence f => .memory (.fence f)
  | e => .early e

def label (x : Fin n × MemEvent) : Label n := .processor x.1 (event x.2)

def seen (shared : PAddr → Bool) (ks : List (Label n)) : History (Fin n) :=
  cut shared (ks.filterMap Label.dataAccess)

theorem seen_cons (l) (ks : List (Label n)) :
    seen shared (l :: ks) = cut shared l.dataAccess.toList ++ seen shared ks := by
  rw [seen, List.filterMap_cons]
  cases l.dataAccess
  · rfl
  · exact List.filterMap_append (l := [_])

theorem Uses.serve {final : Memory (Fin n)} {i Q ks} (h : Uses [y] es)
    (k : Sees shared c (Q.get (.processor i)) y) (rest : Rest p shared final c
      (Q.set (.processor i) (Q.get (.processor i) ++ es.flatMap entries)) (seen shared ks)) :
    Rest p shared final c Q (seen shared ((es.map (i, ·)).map label ++ ks)) := by
  induction es generalizing y Q with
  | nil => simpa [Table.set_get] using rest
  | cons e es ih =>
    rw [List.map_cons, List.map_cons, List.cons_append, seen_cons]
    cases h with
    | take t h =>
      cases h
      cases t <;>
        simp only [List.flatMap_singleton, entries, List.append_nil, Table.set_get] at rest
      · exact rest.load k
      · exact rest
    | pass ok h =>
      have := ih (Q := Q.set (.processor i) (Q.get (.processor i) ++ entries e)) h
        (by simpa only [Table.get_set_self] using sees k ok)
        (by simpa [Table.get_set_self, Table.set_set] using rest)
      rcases e with _ | _ | _ | ⟨_ | _ | _ | _ | _⟩ | _ | _ | _ | _ <;> try cases ok
      · exact this.enqueue
      · exact this.enqueue
      all_goals simp only [entries, List.append_nil, Table.set_get] at this
      · exact this.lfence k.1
      all_goals exact this
    | skip h => exact ih h k rest

theorem Uses.moves (h : Uses rs es) : ∀ e ∈ es, (event e).moves = true := by
  induction h with
  | nil => exact nofun
  | take t _ ih => exact List.forall_mem_cons.2 ⟨by cases t <;> rfl, ih⟩
  | skip _ ih => exact List.forall_mem_cons.2 ⟨rfl, ih⟩
  | @pass _ _ e _ ok _ ih =>
    refine List.forall_mem_cons.2 ⟨?_, ih⟩
    rcases e with _ | _ | _ | ⟨_ | _ | _ | _⟩ | _ | _ | _ | _ <;> first | rfl | cases ok

theorem Effect.passes (ok : passed e = true) :
    Effect shared rs (.memory e) (rs.map (after e)) := by
  cases rs
  · exact .ask
  · exact .pass ok

theorem Effect.skips {loc v} : Effect shared rs (.early (.fetch loc v)) rs := by
  cases rs
  · exact .drop rfl
  · exact .skip

theorem Effect.fence {f} (ok : passed (.fence f) = true) :
    Effect shared rs (.memory (.fence f)) rs := by
  have : after (.fence f) = id :=
    funext fun _ => by cases f <;> simp [after, entries, BufferEntry.bytes, byteAfter]
  simpa [this] using passes (rs := rs) ok

theorem place_values (b : Bytes) :
    b.loc.place (Bits.ofBytes (8 * b.loc.length) (b.map (·.2))) = b := by
  have := (Contents.holds_place (t := .ofFn fun k => (b.getD k (0, 0)).2)
    (loc := List.range b.length) rfl).2 rfl
  rw [Contents.read,
    show List.map _ _ = b.map (·.2) from List.ext_getElem (by simp) (by simp +contextual),
    Contents.holds_iff, Loc.place, List.forall_mem_map] at this
  rw [show b.loc.length = b.length from List.length_map _]
  refine List.ext_getElem (by simp [Loc.place, Bytes.loc]) fun k _ h => ?_
  have := this (k, k) (by simp [List.mem_zipIdx_iff_getElem?, h])
  rw [List.length_range] at this
  dsimp only at this
  simp [Loc.place, Bytes.loc, ← this, h]

theorem quiet_paging (h : e.paging = true) : quiet (.speculative e) = true := by
  cases e <;> cases h <;> rfl

theorem effect {isa cpu ram e} {c d : Processor} (step : Processor.Step isa p cpu ram c e d)
    (clean : Clean shared c.readAhead) (out : ∀ x ∈ e.access, x.foreign.outside shared = true) :
    Effect shared (reads c.readAhead) e (reads d.readAhead) ∧ Clean shared d.readAhead := by
  cases step with
  | answer _ a =>
    show Effect _ _ _ (reads (c.readAhead.bind _)) ∧ Clean _ (c.readAhead.bind _)
    rcases h : c.readAhead with _ | x <;> rw [h] at clean
    · refine ⟨?_, clean⟩
      cases a with
      | @translate _ _ e | @translatePhysical _ _ e => cases e <;> first | exact .ask | exact .drop rfl
      | _ => first | exact .ask | exact .drop rfl
    have kept {rs} : Clean shared (some { x with reads := rs }) := by
      rintro _ ⟨⟩
      exact clean x rfl
    have unread : Clean shared (some x.unread) := by
      rintro _ ⟨⟩
      exact clean x rfl
    cases a with
    | @load loc => cases loc <;> first | exact ⟨.ask, unread⟩ | exact ⟨.ask, nofun⟩
    | @virt q =>
      cases q <;> first
        | exact ⟨.keep rfl rfl, clean⟩
        | exact ⟨by simpa [reads, loaded, List.filter_map, ReadAhead.after, EarlyRead.claimControl,
            Function.comp_def] using .keep rfl rfl, kept⟩
    | @translatePhysical _ _ e => cases e <;> first | exact ⟨.ask, nofun⟩ | exact ⟨.drop rfl, nofun⟩
    | @translate _ _ e _ _ a =>
      rcases e with _ | e <;> (try (have := a.paging; cases e <;> cases this)) <;> first
        | exact ⟨.drop rfl, nofun⟩
        | exact ⟨by simpa [reads, loaded, List.filter_map, ReadAhead.after,
            ProcessorEvent.isWalkUpdate, ProcessorEvent.ofTranslation, Tlb.read, EarlyRead.claim,
            Function.comp_def] using .keep rfl rfl, kept⟩
    | @store k b =>
      have := Effect.passes (shared := shared) (rs := loaded x.reads) (e := .store k b) rfl
      rw [loaded, List.map_map] at this
      simp only [reads, loaded, List.filter_map, ReadAhead.after, Option.bind_some, Option.map_some,
        List.map_map]
      exact ⟨this, by rintro _ ⟨⟩ a m; exact clean x rfl a (List.mem_filter.1 m).1⟩
    | @rmw k =>
      cases k
      · exact ⟨.ask, by rintro _ ⟨⟩ a m; exact clean x rfl a (List.mem_filter.1 m).1⟩
      · exact ⟨.ask, nofun⟩
    | @fence f =>
      rcases f with (_ | _ | _) | _ | _ | _ <;>
        first | exact ⟨.ask, nofun⟩ | exact ⟨.fence rfl, clean⟩
    | @platform q => cases q <;> first | exact ⟨.drop rfl, nofun⟩ | exact ⟨.keep rfl rfl, clean⟩
    | _ => first | exact ⟨.ask, nofun⟩ | exact ⟨.drop rfl, nofun⟩ | exact ⟨.keep rfl rfl, clean⟩
  | @answerEarly _ q _ _ _ x _ held a =>
    rw [held] at clean ⊢
    refine ⟨?_, by rintro _ ⟨⟩; exact clean x rfl⟩
    obtain ⟨_, _, _, _, rs⟩ := x
    cases q <;> try cases a
    · obtain ⟨_, -, ⟨⟩⟩ := Option.map_eq_some_iff.1 a
      rcases rs with _ | ⟨⟨_, _, _, _, _ | _, _⟩, _⟩
      · exact .drop rfl
      · exact .take .fetch
      · exact .skips
    · obtain ⟨_, b, ⟨⟩⟩ := Option.map_eq_some_iff.1 a
      obtain ⟨⟨_, _, _, _, _, _⟩, u, rfl⟩ := Option.map_eq_some_iff.1 b
      obtain ⟨v, w⟩ := Option.filter_eq_some_iff.1 u
      cases rs <;> cases v
      simp only [Bool.and_eq_true, beq_iff_eq] at w
      obtain ⟨⟨-, rfl⟩, rfl⟩ := w
      rw [place_values]
      exact .take .load
  | raise | interrupt | resume => exact ⟨.drop rfl, nofun⟩
