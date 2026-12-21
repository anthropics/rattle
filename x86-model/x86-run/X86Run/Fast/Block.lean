















        simp [get_set, inside, here, show a - b.base ≠ j - b.base by omega]
      List.range'_zero, List.map_nil, List.foldr_nil, Nat.shiftLeft_eq, Nat.add_assoc,
      Nat.reduceAdd]
      simp [get_set, inside]
      · simp [covers] at inside there
      · simp [here]
    (bytes.set! i x).get! j = if i = j then x else bytes.get! j := by
    cases inside : b.covers j
    exact (Nat.add_mod_mod ..).trans (Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le lt this))
    have : 2 ^ (8 * (size + 1)) ≤ 2 ^ 64 := Nat.pow_le_pow_right (by decide) (by omega)
    have lt := value_lt ((List.range' a (size + 1)).map b.contents.get)
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' (Nat.le_of_not_le h)
    omega
    rw [ih, word_eq _ _ (Nat.le_refl _)]
    rw [UInt64.toNat_add, UInt64.toNat_mul, UInt8.toNat_toUInt64, ih _ (by omega)]
    simp only [List.length_cons, List.length_map, List.length_range'] at lt
    simp only [value, Nat.add_sub_cancel, List.range'_succ, List.map_cons, List.foldr_cons,
    simp only [word, value, List.range'_succ, List.map_cons, List.foldr_cons] at *
    · cases there : b.covers j
    · simp [covers] at inside
    · simp [Table.get_set', here]
    · simp [Table.get_set']
  ((List.range' a size).map b.contents.get).foldr (fun x v => x.toNat + 2 ^ 8 * v) 0
  /-- One entry a page, from address 0. A multiple of 8 marks a hole in `bytes`. -/
  /-- The address of the first byte. -/
  /-- The addresses `bytes` does not hold. -/
  b.base ≤ a && a - b.base < b.bytes.size && b.rights.get! (a / pageBytes) % 8 != 0
  base : Nat
  by_cases here : @Eq Nat j a
  bytes : ByteArray
  contents := contents
  else { b with other := b.other.set a x }
  fun_induction read b a size with
  get b a := (b.byte a).toBitVec
  get_eq _ _ := rfl
  grind
  have same : (b.set a x).covers j = b.covers j := by unfold set; split <;> simp [covers]
  if b.covers a then b.bytes.get! (a - b.base) else .ofBitVec (b.other.get a)
  if b.covers a then { b with bytes := b.bytes.set! (a - b.base) (.ofBitVec x) }
  if size ≤ 8 then (b.word a size).toNat else (b.word a 8).toNat + read (a + 8) (size - 8) <<< 64
  induction size generalizing a with
  obtain ⟨data⟩ := bytes
  other : Contents
  read := read
  read_eq b a size := by rw [read_eq]; rfl
  refine Table.ext _ _ fun (j : Nat) => ?_
  rights : ByteArray
  simp only [ByteArray.set!, ByteArray.get!, ← ByteArray.size_data] at *
  simp only [contents, Table.get_ofFn, Table.get_set', byte, same]
  unfold set
  write := List.foldl fun b x => b.set x.1 x.2
  write_eq b bytes := (List.foldl_hom contents fun b x => (b.contents_set ..).symm).symm
  | 0 => 0
  | case1 a size h => exact word_eq b a h
  | case2 a size h ih =>
  | size + 1 => (b.byte a).toUInt64 + 256 * word (a + 1) size
  | succ size ih =>
  | zero => rfl
  · cases inside : b.covers a
  · subst here
-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-! Memory in a byte array, which compiled code updates in place. -/
@[inline] def covers : Bool :=
@[noinline] def byte (b : @& Block) (a : Nat) : UInt8 :=
@[noinline] def set (x : Byte) : Block :=
def contents : Contents := .ofFn fun a => (b.byte a).toBitVec
def read (a size : Nat) : Nat :=
def value (a size : Nat) : Nat :=
def word (a : Nat) : (size : Nat) → UInt64
end Block
end X86.Fast
import X86Run.Fast.Queue
instance : Ram Block where
namespace Block
namespace X86.Fast
structure Block where
theorem contents_set (x) : (b.set a x).contents = b.contents.set a x := by
theorem get_set {bytes : ByteArray} {i x} (h : i < bytes.size) (j) :
theorem read_eq (size) : b.read a size = b.value a size := by
theorem word_eq {size} (h : size ≤ 8) : (b.word a size).toNat = b.value a size := by
variable (b : Block) (a : Nat)
