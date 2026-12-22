















































        ((m.buffer.get i).map BufferEntry.bytes).foldl (byteAfter a) (m.contents.get a) :=
        (loc.map f).foldr (fun b v => b.toNat + 2 ^ 8 * v) 0 := by
      (List.mem_of_mem_take (first ▸ hy)) (List.mem_map_of_mem hy))
      (m.prefetched.get a).map (·.miss (if b then [] else m.changedBy bytes)) := by
      byteAfter a ((older.map BufferEntry.bytes).foldl (byteAfter a) b) e.bytes := by
      if_true, List.map_append, List.map_cons, List.foldl_append, List.foldl_cons, foldl_passes r]
      List.any_eq_false, Bool.not_eq_true] at h
      List.foldl_append, List.foldl_cons, foldl_passes r, written_written]
      List.forall_mem_map.2 fun o ho => BufferEntry.passes_apart (List.all_eq_true.1 h o ho) a m
      Nat.mul_comm _ 256, Nat.mod_mul, Nat.mul_comm 256 (2 ^ (8 * k)), ← Nat.div_div_eq_div_mul]
      x / 2 ^ (8 * k) % 2 ^ (8 * loc.length) =
      ∃ kept, kept.Sublist (m.prefetched.get i) ∧ m' = m.setPrefetched i kept := by
    (d : loc.Nodup) (v : Bits w) : (t.write (loc.place v)).read w loc = v :=
    (foldl_outside (List.forall_mem_map.2 free)).symm
    (free : ∀ a ∈ loc, ∀ e ∈ m.buffer.get i, a ∉ e.bytes.loc) :
    (free : ∀ a ∈ loc, ∀ e ∈ m.buffer.get i, a ∉ e.bytes.loc) : m.unsettled i loc = false := by
    (h : older.all (e.passes p) = true) (a b) :
    (h : ∀ a ∈ loc, t.get a = u.get a) : t.read w loc = u.read w loc := by
    (h : ∀ c ∈ m.prefetched.get i, c.addr = a → c.val = (m.view i).get a) : m.stale i a = [] := by
    (h : ∀ c ∈ m.prefetched.get i, ∀ y ∈ c.bytes, y.1 ∈ loc → y.2 = (m.view i).get y.1)
    (m.codeView i).get a = (m.view i).get a :=
    (m.land b bytes).contents = m.contents.write bytes := rfl
    (m.land b bytes).prefetched.get a =
    (m.land b bytes).view i = (m.overwrite bytes).view i := rfl
    (m.markMissed bytes).get a = (m.prefetched.get a).map (·.miss (m.changedBy bytes)) := rfl
    (m.view i).get a =
    (older.map BufferEntry.bytes).foldl (byteAfter a) (byteAfter a b e.bytes) =
    (served : m.Serve p i (.fetch loc b) m')
    (served : m.Serve p i (.fetch loc b) m') :
    (t.get_write bytes a).symm
    (t.write bytes).get a = byteAfter a (t.get a) bytes := by
    (t.write bytes).holds bytes = true := by
    (v.lane 8 i).toNat = v.toNat / 2 ^ (8 * i) % 256 := by
    (∀ y ∈ loc.zipIdx k, (f y.1).toNat = x / 2 ^ (8 * y.2) % 256) ↔
    b = some (loc.map (m.view i).get) ∧
    bs.foldr (fun b v => b.toNat + 2 ^ 8 * v) 0 < 2 ^ (8 * bs.length) := by
    by_cases e : a = x.1
    byteAfter a (byteAfter a b bytes) bytes = byteAfter a b bytes := by
    byteAfter a b (x :: bytes) = byteAfter a (if a = x.1 then x.2 else b) bytes := by
    byteAfter a b bytes = byteAfter a c bytes := by
    cases d : m.drained i
    changes.map (·.addr) := by
    exact absurd (h c held differs.1) differs.2
    exact congrArg some (List.map_congr_left fun y hy => h x (by simp [held]) y
    exact overlap_eq_false.1 (h.2 _ (List.mem_map_of_mem he)) a ha
    exact ⟨_, .refl _, (setPrefetched_self ..).symm⟩
    exact ⟨_, held ▸ (List.filter_sublist.cons x).append_left newer, rfl⟩
    have := (f a).isLt
    have := b.isLt
    have e (k : Nat) : 2 ^ (8 * (k + 1)) = 2 ^ (8 * k) * 256 := Nat.pow_add 2 (8 * k) 8
    have e : 2 ^ (8 * (bs.length + 1)) = 2 ^ (8 * bs.length) * 256 := Nat.pow_add 2 _ 8
    have ⟨a, b⟩ := List.nodup_cons.1 d
    have ⟨held, differs⟩ := List.mem_filter.1 (show c ∈ m.stale i a from e ▸ .head _)
    m'.view i = m.view i := by
    m.fetched i loc = some (loc.map (m.view i).get) := by
    m.setPrefetched i (m.prefetched.get i) = m := by
    m.view i = (m.pending i).foldl Contents.write m.contents :=
    m.view i = m.contents := by simp [seenBy_eq, pending, drained_iff.1 h]
    newBytes (loc.change old new) = loc.place new := by simp [newBytes, change, place]
    oldBytes (loc.change old new) = loc.place old := by simp [oldBytes, change, place]
    omega
    omega
    q.foldl (byteAfter a) b = b := by
    refine holds_iff.2 (List.forall_mem_cons.2 ⟨?_, holds_iff.1 (ih _ b)⟩)
    rw [Bytes.loc, List.map_map]
    rw [foldl_outside this, foldl_outside this]
    rw [get_write, written_cons, if_pos rfl, written_outside a]
    rw [List.flatMap_eq_nil_iff.2 fresh, settled free] at kept; cases kept
    rw [List.flatMap_eq_nil_iff.2 fresh] at kept; cases kept
    rw [List.zipIdx_cons, List.forall_mem_cons, ih, List.length_cons, e, e, Nat.mul_comm _ 256,
    simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at differs
    simp only [canRmw, avoids, busy, Bool.false_or, Bool.and_eq_true, Bool.not_eq_true',
    simp only [get_seenBy, q, land, overwrite, Contents.get_write, List.map_append, List.map_cons,
    simp only [get_seenBy, q, setBuffer, land, overwrite, Table.get_set', Contents.get_write,
    simp only [List.foldr_cons, List.length_cons, e, Bits.toNat] at ih ⊢
    simp only [List.map_cons, List.foldr_cons, Bits.toNat]
    stale_nil fun c held e => e ▸ h c held _ (.head _) (e ▸ x)
    t.holds bytes = true ↔ ∀ x ∈ bytes, t.get x.1 = x.2 := by simp [holds]
    t.write (x :: bytes) = Contents.write (t.set x.1 x.2) bytes := rfl
    {v : Bits w} : t.holds (loc.place v) = true ↔ v = t.read w loc := by
    · exact ih ((List.mem_cons.1 h).resolve_left e) _ _
    · rfl
    · simp [drained_iff.1 d] at he
    · simp [written_cons, e]
    ← this, holds_iff, Loc.place, List.forall_mem_map]
    ∀ a ∈ e.bytes.loc, a ∉ o.bytes.loc := by
    ∀ a ∈ loc, ∀ e ∈ m.buffer.get i, a ∉ e.bytes.loc := by
    ∃ kept, kept.Sublist (m.prefetched.get i) ∧ m' = m.setPrefetched i kept := by
  ((holds_place hw).1 (t.holds_write ((loc.place_loc v).symm ▸ d))).symm
  (foldl_outside (List.forall_mem_map.2 fun e held => free e (List.mem_filter.1 held).1)).trans
  by_cases h : a ∈ bytes.loc
  by_cases m : a ∈ e.bytes.loc
  Bytes.loc (bytes.filter fun y => y.2 != m.contents.get y.1)
  cases b <;> simp [land, get_missing, Prefetched.miss_nil]
  cases e : m.stale i a with
  cases h with
  cases served with
  cases served with
  cases who with
  cases x <;> cases wish <;> rfl
  exact overlap_eq_false.1 h.2
  have := digits_iff t.get v.toNat loc 0
  have busy : m.drained i = false := by
  have fresh : ∀ a ∈ loc, m.stale i a = [] := fun a x =>
  have lt := value_lt (loc.map t.get)
  induction bs with
  induction bytes generalizing b c with
  induction bytes generalizing b with
  induction bytes generalizing t with
  induction bytes generalizing t with
  induction loc generalizing k with
  induction q generalizing b with
  intro a ha e he
  List.isEmpty_iff
  refine Table.ext _ _ fun a => ?_
  refine ⟨?_, served.fetch_kept⟩
  rfl
  rw [fetched, List.flatMap_eq_nil_iff.2 h]; rfl
  rw [List.length_map] at lt
  rw [Nat.mul_zero, Nat.pow_zero, Nat.div_one, Nat.mod_eq_of_lt v.isLt] at this
  rw [read, Bits.ofBytes, Bits.ofList, BitVec.toNat_eq, BitVec.toNat_ofNat, Nat.mod_eq_of_lt lt,
  rw [read, List.map_congr_left h, read]
  rw [setPrefetched, Table.set_get]
  simp [byteAfter]
  simp [lane, slice, zext, Nat.shiftRight_eq_div_pow]
  simp [newBytes, Bytes.loc]
  simp [place, Bytes.loc, Function.comp_def]
  simp only [BitVec.toNat_eq, Bits.toNat_lane]
  simp only [passes, Bool.and_eq_true, Bool.not_eq_true'] at h
  simpa [unsettled, overlap] using fun e held _ a inside => free a inside e held
  subst hw
  Table.ext _ _ fun a => List.foldl_hom (fun t : Contents => t.get a) fun t bytes =>
  | cons a loc ih =>
  | cons b bs ih =>
  | cons c _ =>
  | cons x bytes ih =>
  | cons x bytes ih =>
  | cons x bytes ih => rw [write_cons, ih, Table.get_set', written_cons]
  | cons x bytes ih => simp_all [written_cons, Bytes.loc]
  | cons x q ih => simp_all [written_outside]
  | fetch => exact ⟨_, List.filter_sublist, rfl⟩
  | fetch | fetchKeeping => exact fetched_fresh fresh
  | fetchEarly _ x _ bytes held _ first =>
  | fetchEarly newer x _ _ held =>
  | fetchKeeping | fetchPatched | fetchRewritten | fetchUnsettled =>
  | fetchPatched _ _ kept | fetchRewritten _ _ kept =>
  | fetchUnsettled _ _ kept =>
  | implicit =>
  | lock => simp [canRmw, busy] at h
  | nil => cases h
  | nil => exact Nat.one_pos
  | nil => rfl
  | nil => rfl
  | nil => rfl
  | nil => rfl
  | nil => rfl
  | nil => simp [Nat.mod_one]
  | propagate _ _ _ q r =>
  | repeatStore _ _ _ q r =>
  · exact written_inside h _ _
  · exact written_outside h
  · have : ∀ x ∈ older.map BufferEntry.bytes, a ∉ x.loc :=
  · rw [written_outside m, written_outside m]
-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-! What a byte of memory holds after a sequence of writes. -/
/-- A fetch only drops copies. -/
/-- A write that lands changes only the `missed` flags of copies. -/
/-- The addresses whose value `bytes` change. -/
@[expose] public section
abbrev Memory.changedBy (m : Memory π) (bytes : Bytes) : Loc :=
end X86
module
namespace X86
public import X86.Machine.Memory
public import X86.Proofs.Basics
theorem Bits.toNat_lane {w : Nat} (v : Bits w) (i : Nat) :
theorem BufferEntry.passes_apart {e o : BufferEntry} (h : e.passes p o = true) :
theorem Contents.get_write (t : Contents) (bytes a) :
theorem Contents.holds_iff {t : Contents} {bytes : Bytes} :
theorem Contents.holds_place {t : Contents} {loc : Loc} {w : Nat} (hw : w = 8 * loc.length)
theorem Contents.holds_write (t : Contents) {bytes : Bytes} (d : bytes.loc.Nodup) :
theorem Contents.read_congr {t u : Contents} {loc : Loc} (w : Nat)
theorem Contents.read_write_place (t : Contents) {loc : Loc} {w : Nat} (hw : w = 8 * loc.length)
theorem Contents.write_cons (t : Contents) (x) (bytes : Bytes) :
theorem digits_iff (f : PAddr → Byte) (x : Nat) (loc : Loc) (k : Nat) :
theorem foldl_outside {q : List Bytes} {a b} (h : ∀ x ∈ q, a ∉ x.loc) :
theorem foldl_passes {older : List BufferEntry} {e : BufferEntry}
theorem Loc.newBytes_change {w : Nat} (loc : Loc) (old new : Bits w) :
theorem Loc.oldBytes_change {w : Nat} (loc : Loc) (old new : Bits w) :
theorem Loc.place_loc {w : Nat} (loc : Loc) (v : Bits w) : (loc.place v).loc = loc := by
theorem Memory.canUpdate_free {m : Memory π} {i loc who} (h : m.canRmw p i loc who = true) :
theorem Memory.codeView_free {m : Memory π} {i a} (free : ∀ e ∈ m.buffer.get i, a ∉ e.bytes.loc) :
theorem Memory.drained_iff {m : Memory π} {i} : m.drained i = true ↔ m.buffer.get i = [] :=
theorem Memory.fetched_fresh {m : Memory π} {i} {loc : Loc} (h : ∀ a ∈ loc, m.stale i a = []) :
theorem Memory.get_missing (m : Memory π) (bytes a) :
theorem Memory.get_seenBy (m : Memory π) (i a) :
theorem Memory.Internal.seenBy [DecidableEq π] {m m' : Memory π} {i} (h : m.Internal p i m') :
theorem Memory.land_buffer (m : Memory π) (b bytes) : (m.land b bytes).buffer = m.buffer := rfl
theorem Memory.land_contents (m : Memory π) (b bytes) :
theorem Memory.land_prefetched (m : Memory π) (b bytes a) :
theorem Memory.land_true (m : Memory π) (bytes) : m.land true bytes = m.overwrite bytes := rfl
theorem Memory.land_view (m : Memory π) (b bytes i) :
theorem Memory.seenBy_drained {m : Memory π} {i} (h : m.drained i = true) :
theorem Memory.seenBy_eq (m : Memory π) (i) :
theorem Memory.Serve.fetch_fresh [DecidableEq π] {m m' : Memory π} {i b} {loc : Loc}
theorem Memory.Serve.fetch_kept [DecidableEq π] {m m' : Memory π} {i b} {loc : Loc}
theorem Memory.setPrefetched_self [DecidableEq π] (m : Memory π) (i) :
theorem Memory.settled {m : Memory π} {i} {loc : Loc}
theorem Memory.stale_nil {m : Memory π} {i a}
theorem newBytes_loc (changes : List ByteUpdate) : (newBytes changes).loc =
theorem overlap_eq_false {l m : Loc} : overlap l m = false ↔ ∀ a ∈ l, a ∉ m := by simp [overlap]
theorem Policy.admits_pick (x : Policy) (wish : Bool) : x.admits (x.pick wish) = true := by
theorem Prefetched.miss_nil (x : Prefetched) : x.miss [] = x := by simp [miss]
theorem value_lt (bs : List Byte) :
theorem written_cons (a b x) (bytes : Bytes) :
theorem written_inside {bytes : Bytes} {a} (h : a ∈ bytes.loc) (b c) :
theorem written_outside {bytes : Bytes} {a b} (h : a ∉ bytes.loc) : byteAfter a b bytes = b := by
theorem written_written (bytes : Bytes) (a b) :
variable {π : Type} {p : Profile}
