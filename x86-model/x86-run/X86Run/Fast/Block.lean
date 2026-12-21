-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import X86Run.Fast.Queue

/-! Memory in a byte array, which compiled code updates in place. -/
namespace X86.Fast

structure Block where
  /-- The address of the first byte. -/
  base : Nat
  bytes : ByteArray
  /-- One entry a page, from address 0. A multiple of 8 marks a hole in `bytes`. -/
  rights : ByteArray
  /-- The addresses `bytes` does not hold. -/
  other : Contents

namespace Block
variable (b : Block) (a : Nat)

@[inline] def covers : Bool :=
  b.base ≤ a && a - b.base < b.bytes.size && b.rights.get! (a / pageBytes) % 8 != 0

@[noinline] def byte (b : @& Block) (a : Nat) : UInt8 :=
  if b.covers a then b.bytes.get! (a - b.base) else .ofBitVec (b.other.get a)

@[noinline] def set (x : Byte) : Block :=
  if b.covers a then { b with bytes := b.bytes.set! (a - b.base) (.ofBitVec x) }
  else { b with other := b.other.set a x }

def word (a : Nat) : (size : Nat) → UInt64
  | 0 => 0
  | size + 1 => (b.byte a).toUInt64 + 256 * word (a + 1) size

def read (a size : Nat) : Nat :=
  if size ≤ 8 then (b.word a size).toNat else (b.word a 8).toNat + read (a + 8) (size - 8) <<< 64

def contents : Contents := .ofFn fun a => (b.byte a).toBitVec

theorem get_set {bytes : ByteArray} {i x} (h : i < bytes.size) (j) :
    (bytes.set! i x).get! j = if i = j then x else bytes.get! j := by
  obtain ⟨data⟩ := bytes
  simp only [ByteArray.set!, ByteArray.get!, ← ByteArray.size_data] at *
  grind

theorem contents_set (x) : (b.set a x).contents = b.contents.set a x := by
  refine Table.ext _ _ fun (j : Nat) => ?_
  have same : (b.set a x).covers j = b.covers j := by unfold set; split <;> simp [covers]
  simp only [contents, Table.get_ofFn, Table.get_set', byte, same]
  unfold set
