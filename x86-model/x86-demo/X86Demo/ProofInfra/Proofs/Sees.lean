
























        ((sees.same _ (valid _ code).1).symm.trans (same _ (valid _ code).1))⟩
      (sees.copies a x held y inside code).trans
      exact held.imp_right (.tail _)
      rest same
      rw [queue, List.mem_append]
      ← seenBy_enqueue] at same
    (free : ∀ a, a ∈ bytes.loc → ∀ e, e ∈ m.buffer.get i → a ∉ e.bytes.loc) :
    (fun code => (Memory.codeView_free (sees.free valid a code)).trans (sees.code valid a code))
    (kept : ∀ x, x ∈ copies → x ∈ m.prefetched.get a) : Sees f (m.setPrefetched a copies) i seen :=
    (same : f.Same seen' ((m.view i).write (pieces.flatMap (·.bytes)))) :
    (sees.copies i x held y inside (code _ used)).trans (sees.code valid i (code _ used)).symm)
    (served : m.Serve p i (.load (Loc.place loc v)) m') :
    (served : m.Serve p i (.rmw who (loc.change old new)) m') :
    (served : m.Serve p i (.store kind bytes) m') : Sees f m' i (seen.write bytes) := by
    (writes : f.Writes (Bytes.loc (pieces.flatMap (·.bytes))))
    AllCopies (fun y => f.code y.1 → y.2 = (seen.write bytes).get y.1) m.prefetched :=
    AllCopies P (dropPrefetched m drops).prefetched
    AllCopies.set sees.copies fun x held => sees.copies a x (kept x held)⟩
    b = some (loc.map seen.get) ∧ Sees f m' i seen := by
    exact (seenBy_free fun e held inside => (valid b code).2 (sees.buffered e held b inside)).symm
    exact ih { sees.enqueue valid here with copies := (sees.copies_write valid here).missing _ }
    exact List.forall_mem_append.2 ⟨sees.buffered, List.forall_mem_singleton.2 writes⟩
    exact ⟨sees.drained, sees.buffered, same, fun a x held y inside code =>
    f.Same (seen.write bytes) (t.write bytes) := by
    fun _ => sees.code valid a⟩
    fun a used => sees.free valid i (code a used)
    have free := Memory.canUpdate_free ready
    have ⟨here, rest⟩ := List.forall_mem_append.1 writes
    nofun
    nomatch (busy_of_internal step).symm.trans (sees.drained a other)
    old = (m.view i).read _ loc ∧ Sees f m' i (seen.write (loc.place new)) := by
    refine ⟨?_, (sees.land valid ?_ ?_).noteWrites _ _⟩
    refine ⟨fun b other => ?_, fun e held => sees.buffered e ?_, same, copies⟩
    rw [Bytes.loc, List.map_append] at writes
    rw [Contents.write, List.foldl_append, ← Contents.write, ← Contents.write,
    rw [List.flatMap_cons] at writes same
    rw [Loc.newBytes_change]
    rw [Loc.oldBytes_change, Contents.holds_place rfl] at current
    rw [Memory.enqueue, queue_setQueue]
    rw [valid.code_write writes code, sees.copies a x held y inside code]
    rw [← newBytes_loc, Loc.newBytes_change, Loc.place_loc] at free
    seenBy_overwrite free ▸ sees.same.write bytes
    Sees f (enqueueAll m i pieces) i seen' := by
    Sees f (m.enqueue i e) i (seen.write e.bytes) where
    Sees f (m.land noticed bytes) i (seen.write bytes) where
    sees.setPrefetched fun _ held => kept.subset held⟩
    v = (m.view i).read w loc ∧ Sees f m' i seen := by
    {a} (code : f.code a) : (seen.write bytes).get a = seen.get a := by
    · exact (drained_setQueue other).trans (sees.drained b other)
    · rw [current, Contents.read_congr _ fun a inside => seenBy_free (free a inside)]
    · rw [queue_setQueue, List.mem_append] at held
    · rwa [Loc.place_loc]
    · rwa [Loc.place_loc]
  buffered := by
  buffered := sees.buffered
  by_cases own : a = i
  by_cases own : a = i
  cases served with
  cases served with
  cases served with
  cases served with
  cases step with
  copies := (sees.copies_write valid writes).land _ _
  copies := sees.copies_write valid writes
  drained := sees.drained
  drained a other := (drained_setQueue other).trans (sees.drained a other)
  exact written_outside fun inside => (valid a code).2 (writes a inside)
  exact ⟨congrArg some (List.map_congr_left fun a x => sees.code valid i (code a x)),
  fun a x held y inside code => by
  have copies := AllCopies.internal sees.copies step
  have own : a = i := Decidable.byContradiction fun other =>
  have same := step.seenBy ▸ sees.same
  induction pieces generalizing m seen with
  intro a stable
  obtain ⟨rfl, _, kept, rfl⟩ := served.fetch_fresh (fun x held y inside used =>
  rw [Contents.get_write, Contents.get_write, same a stable]
  rw [Contents.get_write]
  rw [← sees.same b (valid b code).1]
  same := seenBy_enqueue (m := m) e ▸ sees.same.write e.bytes
  same := show f.Same _ ((m.overwrite bytes).view i) from
  subst own
  {seen : Contents}
  | .device _, x, held => all _ x held
  | .processor _, x, held => all _ x (List.mem_filter.1 held).1
  | buffered k => exact sees.enqueue valid (e := .fence k) nofun
  | cons e _ ih =>
  | discardPrefetch => exact sees.setPrefetched nofun
  | discardRewritten => exact sees.setPrefetched fun _ held => (List.mem_filter.1 held).1
  | drain => exact sees
  | lfence => exact sees
  | load _ _ current => exact ⟨(Contents.holds_place size).1 current, sees⟩
  | nil =>
  | propagate older e newer queue =>
  | repeatStore => exact ⟨sees.drained, sees.buffered, same, copies⟩
  | rmw _ _ ready current =>
  | store => exact (sees.enqueue valid (e := .write kind bytes) writes).noteWrites _ _
  · exact fun e held inside => (valid b code).2 (sees.buffered e (own ▸ held) b inside)
  · rw [Memory.drained_iff.1 (sees.drained a own)]
  · rw [Memory.seenBy_drained (sees.drained a own)]
  · rw [own]
  ⟨sees.drained, sees.buffered, sees.same,
  ⟨sees.drained, sees.buffered, sees.same, AllCopies.add sees.copies b
  ⟨sees.drained, sees.buffered, sees.same, AllCopies.drop sees.copies drops⟩
  ⟨sees.drained, sees.buffered, sees.same, AllCopies.note sees.copies kind loc⟩
-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-! Memory as the only agent with buffered stores sees it. -/
/-- Every agent sees the same code. -/
@[expose] public section
end Sees
end X86.User
include sees
include valid
module
namespace Sees
namespace X86.User
public import X86Demo.ProofInfra.Follows
public import X86Demo.ProofInfra.Proofs.Lent
theorem addCopy {a b} : Sees f (m.addPrefetched a b) i seen :=
theorem AllCopies.drop {P} (all : AllCopies P m.prefetched) (drops) :
theorem code (a) {b} (code : f.code b) : (m.view a).get b = seen.get b := by
theorem copies_write {bytes : Bytes} (writes : f.Writes bytes.loc) :
theorem dropCopies {drops} : Sees f (dropPrefetched m drops) i seen :=
theorem enqueue {e : BufferEntry} (writes : f.Writes e.bytes.loc) :
theorem enqueueAll {pieces : List BufferEntry} {seen' : Contents}
theorem fence {x} (served : m.Serve p i (.fence x) m') : Sees f m' i seen := by
theorem fetch {loc b} (code : ∀ a, a ∈ loc → f.code a) (served : m.Serve p i (.fetch loc b) m') :
theorem Footprint.Same.write {t : Contents} (same : f.Same seen t) (bytes : Bytes) :
theorem Footprint.Valid.code_write (valid : f.Valid) {bytes : Bytes} (writes : f.Writes bytes.loc)
theorem free (a) {b} (code : f.code b) : ∀ e ∈ m.buffer.get a, b ∉ e.bytes.loc := by
theorem internal {a} (step : m.Internal p a m') : Sees f m' i seen := by
theorem land {noticed} {bytes : Bytes} (writes : f.Writes bytes.loc)
theorem load {w loc} {v : Bits w} (size : w = 8 * List.length loc)
theorem noteWrites (kind) (loc : Loc) : Sees f (m.noteWrites i kind loc) i seen :=
theorem setPrefetched {a copies}
theorem store {kind} {bytes : Bytes} (writes : f.Writes bytes.loc)
theorem update {who} {loc : Loc} {old new : loc.Value} (writes : f.Writes loc)
variable (sees : Sees f m i seen)
variable (valid : f.Valid)
variable {p : Profile} {f : Footprint} {m m' : Memory Nat} {i : Agent Nat}
