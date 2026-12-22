




























        have := s.inside x m
        omega
        simp [Slot.matters] at far
      exact ih.trans (by simp [stores, written_outside this])
      have : x ∉ s.entry.bytes.loc := fun m => by
    (entries (near q a size)).any (·.isFence .mfence) = (entries q).any (·.isFence .mfence) := by
    (forwardsWhole (stores close) loc || p.allows .partialForwarding))
    (h : canLoad p (near q a size) (List.range' a size) = true) :
    (m.view i).get x = (stores (near q a size)).foldl (byteAfter x) (m.contents.get x) := by
    (stores (near q a size)).foldl (byteAfter x) b = (stores q).foldl (byteAfter x) b := by
    Bits.ofBytes _ ((List.range' a size).map fun x => pending.foldl (byteAfter x) (Ram.get ram x))
    Bits.ofNat (8 * size) (read s a size) = (contents s).read (8 * size) (List.range' a size)
    forwardsWhole (stores q) (List.range' a size) := by
    have := s.inside x m
    high ≤ highest high bytes ∧ ∀ a ∈ bytes.loc, a ≤ highest high bytes := by
    let pending := stores close
    List.find?_map, List.find?_filter]
    m.canLoad p i (List.range' a size) = true := by
    next far =>
    obtain ⟨x, r, m⟩ := h'
    omega
    refine congrArg (Bits.ofBytes _) (List.map_congr_left fun x h => ?_)
    refine Contents.read_congr _ fun x h => ?_
    rfl
    rw [List.filter_cons]
    rw [Ram.read_eq]
    rw [seenBy_near queue h, contents, Ram.get_eq]
    rw [seenBy_near queue h, List.isEmpty_iff.1 e, contents]
    seen ram (near q a size) a size = (m.view i).read (8 * size) (List.range' a size) := by
    simp [h, Slot.matters]
    simp [Memory.pending, queue, entries, stores, Function.comp_def]
    simp only [overlap, List.any_eq_true, List.mem_range'_1, List.contains_iff_mem] at h'
    split
    · exact ih
    ← forwards_near]
    ⟨(lowest_le ..).2 a h, (le_highest ..).2 a h⟩⟩
  (first ≤ s.high && s.low < past) || s.entry matches .fence .mfence
  (low high : Nat)
  cases h : overlap (List.range' a size) s.entry.bytes.loc
  close.isEmpty || (!(entries close).any (·.isFence .mfence) &&
  congr 1
  congr 3
  contents : σ → Contents
  contents := id
  entry : BufferEntry
  fun_induction highest high bytes <;> simp_all [Bytes.loc, Nat.max_le]
  fun_induction isRun a loc <;> simp_all [List.range'_succ]
  fun_induction lowest low bytes <;> simp_all [Bytes.loc, Nat.le_min]
  funext s
  funext s
  get : σ → PAddr → Byte
  get := Table.get
  get_eq : ∀ s a, get s a = (contents s).get a
  get_eq _ _ := rfl
  have pending : m.pending i = stores q := by
  if close.isEmpty then Bits.ofNat _ (Ram.read ram a size) else
  if q.any (·.matters a (a + size)) then q.filter (·.matters a (a + size)) else []
  induction q generalizing b with
  inside : ∀ a : Nat, a ∈ entry.bytes.loc → low ≤ a ∧ a ≤ high
  next =>
  next e =>
  next h => exact (List.filter_eq_nil_iff.2 (by simpa using h)).symm
  next h => exact h.2
  next h => exact h.2
  rcases Bool.or_eq_true_iff.1 h with e | h
  rcases h : s.entry with _ | _ | _ | _ <;> simp [h, Slot.matters, BufferEntry.isFence]
  read : σ → PAddr → (size : Nat) → Nat
  read t a size := (t.read (8 * size) (List.range' a size)).toNat
  read_eq : ∀ s a size,
  read_eq _ _ _ := by simp
  rw [List.mem_range'_1] at h
  rw [Memory.canLoad, Memory.fenced, queue, pending, ← fenced_near (a := a) (size := size),
  rw [near_eq]
  rw [written_near h]
  simp [entries, Function.comp_def, Slot.of]
  simp [Memory.view, Memory.pending, queue, entries, stores, Function.comp_def]
  simp only [entries, near_eq, List.any_map, List.any_filter]
  simp only [forwardsWhole, stores, near_eq, ← List.map_reverse, ← List.filter_reverse,
  split
  split
  unfold near
  unfold seen
  write : σ → Bytes → σ
  write := Contents.write
  write_eq : ∀ s bytes, contents (write s bytes) = (contents s).write bytes
  write_eq _ _ := rfl
  | [] => high
  | [] => low
  | [] => true
  | cons s q ih =>
  | nil => rfl
  | x :: rest => highest (max high x.1) rest
  | x :: rest => lowest (min low x.1) rest
  | x :: rest => x == a && isRun (a + 1) rest
  · have h' := h
  · rfl
  · rwa [Bool.or_comm]
  · simp [h]
  · simp [List.isEmpty_iff.1 e, entries, stores, forwardsWhole]
  ⟨e, lowest (e.bytes.headD (1, 0#8)).1 e.bytes, highest 0 e.bytes, fun a h =>
-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-! Memory contents behind an interface, and a store buffer whose entries know their range. -/
/-- Memory seen through the entries `close`. -/
/-- The entries that matter to a load. -/
@[inline] def seen (ram : σ) (close : List Slot) (a size : Nat) : Bits (8 * size) :=
@[inline] def Slot.matters (s : Slot) (first past : Nat) : Bool :=
class Ram (σ : Type) where
def canLoad (p : Profile) (close : List Slot) (loc : Loc) : Bool :=
def entries (q : List Slot) : List BufferEntry := q.map (·.entry)
def highest (high : Nat) : Bytes → Nat
def isRun (a : Nat) : Loc → Bool
def lowest (low : Nat) : Bytes → Nat
def near (q : List Slot) (a size : Nat) : List Slot :=
def Slot.of (e : BufferEntry) : Slot :=
def stores (q : List Slot) : List Bytes := q.map (·.entry.bytes)
end X86.Fast
import X86.Proofs.Bytes
instance : Ram Contents where
namespace X86.Fast
structure Slot where
theorem canLoad_near {p} (queue : m.buffer.get i = entries q)
theorem entries_of (q : List BufferEntry) : entries (q.map .of) = q := by
theorem fenced_near :
theorem forwards_near : forwardsWhole (stores (near q a size)) (List.range' a size) =
theorem isRun_eq {loc : Loc} (h : isRun a loc = true) : List.range' a loc.length = loc := by
theorem le_highest (high bytes) :
theorem lowest_le (low bytes) : lowest low bytes ≤ low ∧ ∀ a ∈ bytes.loc, lowest low bytes ≤ a := by
theorem near_eq (q a size) : near q a size = q.filter (·.matters a (a + size)) := by
theorem seen_eq (queue : m.buffer.get i = entries q) (contents : m.contents = Ram.contents ram) :
theorem seenBy_near (queue : m.buffer.get i = entries q) {x} (h : x ∈ List.range' a size) :
theorem written_near {x b} (h : x ∈ List.range' a size) :
variable {n : Nat} {m : Memory (Fin n)} {i : Agent (Fin n)} {ram : σ}
variable {q : List Slot} {a size : Nat}
variable {σ : Type} [Ram σ]
