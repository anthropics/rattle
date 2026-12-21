-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import X86.Proofs.Bytes

/-! Memory contents behind an interface, and a store buffer whose entries know their range. -/
namespace X86.Fast

class Ram (σ : Type) where
  contents : σ → Contents
  get : σ → PAddr → Byte
  read : σ → PAddr → (size : Nat) → Nat
  write : σ → Bytes → σ
  get_eq : ∀ s a, get s a = (contents s).get a
  read_eq : ∀ s a size,
    Bits.ofNat (8 * size) (read s a size) = (contents s).read (8 * size) (List.range' a size)
  write_eq : ∀ s bytes, contents (write s bytes) = (contents s).write bytes

instance : Ram Contents where
  contents := id
  get := Table.get
  read t a size := (t.read (8 * size) (List.range' a size)).toNat
  write := Contents.write
  get_eq _ _ := rfl
  read_eq _ _ _ := by simp
  write_eq _ _ := rfl

structure Slot where
  entry : BufferEntry
  (low high : Nat)
  inside : ∀ a : Nat, a ∈ entry.bytes.loc → low ≤ a ∧ a ≤ high

def lowest (low : Nat) : Bytes → Nat
  | [] => low
  | x :: rest => lowest (min low x.1) rest

def highest (high : Nat) : Bytes → Nat
  | [] => high
  | x :: rest => highest (max high x.1) rest

theorem lowest_le (low bytes) : lowest low bytes ≤ low ∧ ∀ a ∈ bytes.loc, lowest low bytes ≤ a := by
  fun_induction lowest low bytes <;> simp_all [Bytes.loc, Nat.le_min]
  next h => exact h.2

theorem le_highest (high bytes) :
    high ≤ highest high bytes ∧ ∀ a ∈ bytes.loc, a ≤ highest high bytes := by
  fun_induction highest high bytes <;> simp_all [Bytes.loc, Nat.max_le]
  next h => exact h.2

def Slot.of (e : BufferEntry) : Slot :=
  ⟨e, lowest (e.bytes.headD (1, 0#8)).1 e.bytes, highest 0 e.bytes, fun a h =>
    ⟨(lowest_le ..).2 a h, (le_highest ..).2 a h⟩⟩

def entries (q : List Slot) : List BufferEntry := q.map (·.entry)

theorem entries_of (q : List BufferEntry) : entries (q.map .of) = q := by
  simp [entries, Function.comp_def, Slot.of]

@[inline] def Slot.matters (s : Slot) (first past : Nat) : Bool :=
  (first ≤ s.high && s.low < past) || s.entry matches .fence .mfence

/-- The entries that matter to a load. -/
def near (q : List Slot) (a size : Nat) : List Slot :=
  if q.any (·.matters a (a + size)) then q.filter (·.matters a (a + size)) else []

theorem near_eq (q a size) : near q a size = q.filter (·.matters a (a + size)) := by
  unfold near
  split
  · rfl
  next h => exact (List.filter_eq_nil_iff.2 (by simpa using h)).symm

def stores (q : List Slot) : List Bytes := q.map (·.entry.bytes)

variable {q : List Slot} {a size : Nat}

theorem written_near {x b} (h : x ∈ List.range' a size) :
    (stores (near q a size)).foldl (byteAfter x) b = (stores q).foldl (byteAfter x) b := by
  rw [List.mem_range'_1] at h
  rw [near_eq]
  induction q generalizing b with
  | nil => rfl
  | cons s q ih =>
    rw [List.filter_cons]
