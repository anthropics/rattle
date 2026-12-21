-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Std.Data.HashMap
import X86.Proofs.Bytes

/-! Memory as a map of pages, which compiled code updates in place. -/
namespace X86.User.Runner

structure Ram where
  /-- By frame. A page of the wrong size is not held yet. -/
  pages : Std.HashMap Nat ByteArray
  /-- The bytes that are not held: these below `limit`, and zeros above. -/
  initial : Contents
  limit : Nat

namespace Ram
variable (m : Ram) (a : Nat)

@[inline] def page (frame : Nat) : ByteArray := m.pages.getD frame .empty

@[noinline] def unheld (m : @& Ram) (a : Nat) : UInt8 :=
  if a < m.limit then .ofBitVec (m.initial.get a) else 0

@[inline] def byte : UInt8 :=
  let page := m.page (a / 4096)
  if page.size = 4096 then page.get! (a % 4096) else m.unheld a

/-- The frame holds zeros and was never written. -/
def blank (frame : Nat) : Bool := (m.page frame).size != 4096 && m.limit ≤ frame * 4096

def contents : Contents := .ofFn fun a => (m.byte a).toBitVec

def copy (m : @& Ram) (a size : Nat) : ByteArray := ⟨.ofFn (n := size) fun k => m.unheld (a + k)⟩

def zeros : ByteArray := ⟨.replicate 4096 0⟩

@[noinline] def fill (frame : Nat) : Ram :=
  let page := if frame * 4096 < m.limit then m.copy (frame * 4096) 4096 else zeros
  { m with pages := m.pages.insert frame page }

@[inline] def hold (frame : Nat) : Ram := if (m.page frame).size = 4096 then m else m.fill frame

/-- Apart from `set`, so that it works in place. -/
@[noinline] def setByte (x : UInt8) (pages : Std.HashMap Nat ByteArray) :
    Std.HashMap Nat ByteArray :=
  pages.modify (a / 4096) (·.set! (a % 4096) x)

def set (x : Byte) : Ram :=
  let m := m.hold (a / 4096)
  { m with pages := setByte a (.ofBitVec x) m.pages }

def write (bytes : Bytes) : Ram := bytes.foldl (fun m x => m.set x.1 x.2) m

def place (m : Ram) : Loc → List Byte → Ram
  | a :: loc, b :: bytes => place (m.set a b) loc bytes
  | _, _ => m

def bytes (m : @& Ram) (loc : Loc) : List Byte := loc.map fun a => (m.byte a).toBitVec

/-- The value of the first bytes, up to `count` of them. -/
def word (m : @& Ram) : (count : Nat) → Loc → UInt64
  | count + 1, a :: rest => (m.byte a).toUInt64 + 256 * word m count rest
  | _, _ => 0

def number (m : @& Ram) (loc : Loc) : Nat :=
  if loc.length ≤ 8 then (m.word 8 loc).toNat
  else (m.word 8 loc).toNat + number m (loc.drop 8) <<< 64
termination_by loc.length
decreasing_by simp; omega

@[inline] def read (loc : Loc) : loc.Value := Bits.ofNat _ (m.number loc)

theorem blank_zero (blank : m.blank (a / 4096)) : m.contents.get a = 0#8 := by
  simp only [Ram.blank, Bool.and_eq_true, bne_iff_ne, decide_eq_true_eq] at blank
  simp [contents, byte, unheld, blank.1, show ¬ a < m.limit by omega]

theorem size_copy (size) : (m.copy a size).size = size := Array.size_ofFn

theorem get_copy {size k} (h : k < size) : (m.copy a size).get! k = m.unheld (a + k) := by
  simp [copy, ByteArray.get!, h]

theorem copy_zeros {size} (above : m.limit ≤ a) : m.copy a size = ⟨.replicate size 0⟩ := by
  refine congrArg _ (Array.ext (by simp) fun k _ _ => ?_)
  simp [unheld, show ¬ a + k < m.limit by omega]

theorem page_fill (frame j) :
    (m.fill frame).page j = if j = frame then m.copy (frame * 4096) 4096 else m.page j := by
  have : (if frame * 4096 < m.limit then m.copy (frame * 4096) 4096 else zeros) =
      m.copy (frame * 4096) 4096 := ite_eq_left_iff.2 fun h => (m.copy_zeros _ (by omega)).symm
  simp only [page, fill, this]
  grind

theorem size_hold (frame) : ((m.hold frame).page frame).size = 4096 := by
  unfold hold
  split
  · assumption
