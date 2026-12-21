-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
module

public import X86.Machine.Memory
public import X86.Proofs.Basics

/-! What a byte of memory holds after a sequence of writes. -/

@[expose] public section
namespace X86
variable {π : Type} {p : Profile}

theorem Policy.admits_pick (x : Policy) (wish : Bool) : x.admits (x.pick wish) = true := by
  cases x <;> cases wish <;> rfl

theorem written_cons (a b x) (bytes : Bytes) :
    byteAfter a b (x :: bytes) = byteAfter a (if a = x.1 then x.2 else b) bytes := by
  simp [byteAfter]

theorem Contents.write_cons (t : Contents) (x) (bytes : Bytes) :
    t.write (x :: bytes) = Contents.write (t.set x.1 x.2) bytes := rfl

theorem Contents.get_write (t : Contents) (bytes a) :
    (t.write bytes).get a = byteAfter a (t.get a) bytes := by
  induction bytes generalizing t with
  | nil => rfl
  | cons x bytes ih => rw [write_cons, ih, Table.get_set', written_cons]

theorem Contents.holds_iff {t : Contents} {bytes : Bytes} :
    t.holds bytes = true ↔ ∀ x ∈ bytes, t.get x.1 = x.2 := by simp [holds]

theorem written_outside {bytes : Bytes} {a b} (h : a ∉ bytes.loc) : byteAfter a b bytes = b := by
  induction bytes generalizing b with
  | nil => rfl
  | cons x bytes ih => simp_all [written_cons, Bytes.loc]

theorem Memory.drained_iff {m : Memory π} {i} : m.drained i = true ↔ m.buffer.get i = [] :=
  List.isEmpty_iff

theorem Memory.seenBy_eq (m : Memory π) (i) :
    m.view i = (m.pending i).foldl Contents.write m.contents :=
  Table.ext _ _ fun a => List.foldl_hom (fun t : Contents => t.get a) fun t bytes =>
    (t.get_write bytes a).symm

theorem Memory.seenBy_drained {m : Memory π} {i} (h : m.drained i = true) :
    m.view i = m.contents := by simp [seenBy_eq, pending, drained_iff.1 h]

theorem Loc.place_loc {w : Nat} (loc : Loc) (v : Bits w) : (loc.place v).loc = loc := by
  simp [place, Bytes.loc, Function.comp_def]

theorem Loc.oldBytes_change {w : Nat} (loc : Loc) (old new : Bits w) :
    oldBytes (loc.change old new) = loc.place old := by simp [oldBytes, change, place]

theorem Loc.newBytes_change {w : Nat} (loc : Loc) (old new : Bits w) :
    newBytes (loc.change old new) = loc.place new := by simp [newBytes, change, place]

theorem Bits.toNat_lane {w : Nat} (v : Bits w) (i : Nat) :
    (v.lane 8 i).toNat = v.toNat / 2 ^ (8 * i) % 256 := by
  simp [lane, slice, zext, Nat.shiftRight_eq_div_pow]

theorem digits_iff (f : PAddr → Byte) (x : Nat) (loc : Loc) (k : Nat) :
    (∀ y ∈ loc.zipIdx k, (f y.1).toNat = x / 2 ^ (8 * y.2) % 256) ↔
      x / 2 ^ (8 * k) % 2 ^ (8 * loc.length) =
        (loc.map f).foldr (fun b v => b.toNat + 2 ^ 8 * v) 0 := by
  induction loc generalizing k with
  | nil => simp [Nat.mod_one]
  | cons a loc ih =>
    have := (f a).isLt
    have e (k : Nat) : 2 ^ (8 * (k + 1)) = 2 ^ (8 * k) * 256 := Nat.pow_add 2 (8 * k) 8
    rw [List.zipIdx_cons, List.forall_mem_cons, ih, List.length_cons, e, e, Nat.mul_comm _ 256,
      Nat.mul_comm _ 256, Nat.mod_mul, Nat.mul_comm 256 (2 ^ (8 * k)), ← Nat.div_div_eq_div_mul]
    simp only [List.map_cons, List.foldr_cons, Bits.toNat]
    omega

theorem value_lt (bs : List Byte) :
    bs.foldr (fun b v => b.toNat + 2 ^ 8 * v) 0 < 2 ^ (8 * bs.length) := by
  induction bs with
  | nil => exact Nat.one_pos
  | cons b bs ih =>
    have := b.isLt
    have e : 2 ^ (8 * (bs.length + 1)) = 2 ^ (8 * bs.length) * 256 := Nat.pow_add 2 _ 8
    simp only [List.foldr_cons, List.length_cons, e, Bits.toNat] at ih ⊢
    omega

theorem Contents.holds_place {t : Contents} {loc : Loc} {w : Nat} (hw : w = 8 * loc.length)
    {v : Bits w} : t.holds (loc.place v) = true ↔ v = t.read w loc := by
  subst hw
  have lt := value_lt (loc.map t.get)
  have := digits_iff t.get v.toNat loc 0
  rw [List.length_map] at lt
  rw [Nat.mul_zero, Nat.pow_zero, Nat.div_one, Nat.mod_eq_of_lt v.isLt] at this
  rw [read, Bits.ofBytes, Bits.ofList, BitVec.toNat_eq, BitVec.toNat_ofNat, Nat.mod_eq_of_lt lt,
    ← this, holds_iff, Loc.place, List.forall_mem_map]
  simp only [BitVec.toNat_eq, Bits.toNat_lane]

theorem Contents.holds_write (t : Contents) {bytes : Bytes} (d : bytes.loc.Nodup) :
    (t.write bytes).holds bytes = true := by
  induction bytes generalizing t with
  | nil => rfl
  | cons x bytes ih =>
    have ⟨a, b⟩ := List.nodup_cons.1 d
    refine holds_iff.2 (List.forall_mem_cons.2 ⟨?_, holds_iff.1 (ih _ b)⟩)
    rw [get_write, written_cons, if_pos rfl, written_outside a]

theorem Contents.read_write_place (t : Contents) {loc : Loc} {w : Nat} (hw : w = 8 * loc.length)
    (d : loc.Nodup) (v : Bits w) : (t.write (loc.place v)).read w loc = v :=
  ((holds_place hw).1 (t.holds_write ((loc.place_loc v).symm ▸ d))).symm

theorem Contents.read_congr {t u : Contents} {loc : Loc} (w : Nat)
    (h : ∀ a ∈ loc, t.get a = u.get a) : t.read w loc = u.read w loc := by
  rw [read, List.map_congr_left h, read]

theorem Memory.stale_nil {m : Memory π} {i a}
    (h : ∀ c ∈ m.prefetched.get i, c.addr = a → c.val = (m.view i).get a) : m.stale i a = [] := by
  cases e : m.stale i a with
  | nil => rfl
  | cons c _ =>
    have ⟨held, differs⟩ := List.mem_filter.1 (show c ∈ m.stale i a from e ▸ .head _)
    simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at differs
    exact absurd (h c held differs.1) differs.2

theorem Memory.settled {m : Memory π} {i} {loc : Loc}
    (free : ∀ a ∈ loc, ∀ e ∈ m.buffer.get i, a ∉ e.bytes.loc) : m.unsettled i loc = false := by
  simpa [unsettled, overlap] using fun e held _ a inside => free a inside e held

theorem Memory.fetched_fresh {m : Memory π} {i} {loc : Loc} (h : ∀ a ∈ loc, m.stale i a = []) :
    m.fetched i loc = some (loc.map (m.view i).get) := by
  rw [fetched, List.flatMap_eq_nil_iff.2 h]; rfl

theorem Memory.setPrefetched_self [DecidableEq π] (m : Memory π) (i) :
    m.setPrefetched i (m.prefetched.get i) = m := by
  rw [setPrefetched, Table.set_get]

