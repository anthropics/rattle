








































      exact congrArg _ (by omega)
      if j / 4096 = a / 4096 then (m.page (a / 4096)).set! (a % 4096) y else m.page (j / 4096) := by
      List.length_take] at *
      m.copy (frame * 4096) 4096 := ite_eq_left_iff.2 fun h => (m.copy_zeros _ (by omega)).symm
      Nat.pow_le_pow_right (by decide) (by simp [bytes]; omega)
      rw [same, if_neg missing, if_pos (size_copy ..), get_copy _ _ (by omega)]
    (bytes.set! i x).get! j = if j = i then x else bytes.get! j := by
    (m.fill frame).page j = if j = frame then m.copy (frame * 4096) 4096 else m.page j := by
    (m.word count loc).toNat = value (m.bytes (loc.take count)) := by
    (of initial limit).contents = initial := by
    cases e : m.pages[b]? <;> grind [ByteArray.size_empty]
    exact (Nat.add_mod_mod ..).trans (Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le lt this))
    generalize a / 4096 = b, j / 4096 = d at *
    have : (j % 4096 = a % 4096) = (j = a) := by grind
    have : 2 ^ (8 * (m.bytes ((a :: rest).take (count + 1))).length) ≤ 2 ^ 64 :=
    have := value_append (m.bytes (loc.take 8)) (m.bytes (loc.drop 8))
    have lt := value_lt (m.bytes ((a :: rest).take (count + 1)))
    next => rfl
    next same =>
    rw [ih, word_eq _ (Nat.le_refl _), Nat.shiftLeft_eq]
    rw [UInt64.toNat_add, UInt64.toNat_mul, UInt8.toNat_toUInt64, ih (by omega)]
    rwa [show min 8 loc.length = 8 by omega, eq_comm] at this
    simp [same, size, get_set, Nat.mod_lt, this]
    simp only [byte, page_fill]
    simp only [bytes, ← List.map_append, List.take_append_drop, List.length_map,
    simp only [Ram.page, setByte, Std.HashMap.getD_eq_getD_getElem?] at *
    split
    split <;> rfl
    Std.HashMap Nat ByteArray :=
    value (low ++ high) = value low + value high * 2 ^ (8 * low.length) := by
  (List.foldl_hom contents fun m _ => (m.contents_set ..).symm).symm
  /-- By frame. A page of the wrong size is not held yet. -/
  /-- The bytes that are not held: these below `limit`, and zeros above. -/
  by_cases low : a < limit
  congrArg Table.ofFn (funext fun a => congrArg UInt8.toBitVec (m.byte_hold a frame))
  else (m.word 8 loc).toNat + number m (loc.drop 8) <<< 64
  fun_induction number m loc with
  fun_induction word m count loc with
  generalize m.hold (a / 4096) = m at *
  grind
  grind
  have : (if frame * 4096 < m.limit then m.copy (frame * 4096) 4096 else zeros) =
  have page (y) : Ram.page { m with pages := setByte a y m.pages } (j / 4096) =
  have size := m.size_hold (a / 4096)
  if a < m.limit then .ofBitVec (m.initial.get a) else 0
  if loc.length ≤ 8 then (m.word 8 loc).toNat
  if page.size = 4096 then page.get! (a % 4096) else m.unheld a
  induction loc generalizing m bytes with
  induction low with
  initial : Contents
  let m := m.hold (a / 4096)
  let page := if frame * 4096 < m.limit then m.copy (frame * 4096) 4096 else zeros
  let page := m.page (a / 4096)
  limit : Nat
  next missing =>
  next other => rw [if_neg fun (e : j = a) => other (e ▸ rfl)]; rfl
  next same =>
  obtain ⟨data⟩ := bytes
  pages : Std.HashMap Nat ByteArray
  pages.modify (a / 4096) (·.set! (a % 4096) x)
  refine congrArg _ (Array.ext (by simp) fun k _ _ => ?_)
  refine Table.ext _ _ fun (a : Nat) => ?_
  refine Table.ext _ _ fun (j : Nat) => ?_
  rw [read, number_eq]; rfl
  rw [← m.contents_hold (a / 4096), Table.get_set']
  simp [contents, byte, unheld, blank.1, show ¬ a < m.limit by omega]
  simp [copy, ByteArray.get!, h]
  simp [unheld, show ¬ a + k < m.limit by omega]
  simp only [ByteArray.set!, ByteArray.get!, ← ByteArray.size_data] at *
  simp only [contents, Table.get_ofFn, byte, page]
  simp only [page, fill, this]
  simp only [Ram.blank, Bool.and_eq_true, bne_iff_ne, decide_eq_true_eq] at blank
  split
  split
  split
  unfold hold
  unfold hold
  unfold set
  { m with pages := m.pages.insert frame page }
  { m with pages := setByte a (.ofBitVec x) m.pages }
  | _, _ => 0
  | _, _ => m
  | a :: loc, b :: bytes => place (m.set a b) loc bytes
  | case1 count a rest ih =>
  | case1 loc h => rw [word_eq _ (Nat.le_refl _), List.take_of_length_le h]
  | case2 count loc other => cases count <;> cases loc <;> first | rfl | cases other _ _ _ rfl rfl
  | case2 loc h ih =>
  | cons => simp only [value, List.cons_append, List.foldr_cons, List.length_cons] at *; grind
  | cons _ _ ih => cases bytes <;> first | rfl | exact ih ..
  | count + 1, a :: rest => (m.byte a).toUInt64 + 256 * word m count rest
  | nil => rfl
  | nil => simp [value]
  · assumption
  · rfl
  · simp [contents, byte, page, unheld, of, low, zeros a (Nat.le_of_not_lt low)]
  · simp [contents, byte, page, unheld, of, low]
  · simp [page_fill, size_copy]
-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-! Memory as a map of pages, which compiled code updates in place. -/
/-- Apart from `set`, so that it works in place. -/
/-- Nothing is held at first. -/
/-- The frame holds zeros and was never written. -/
/-- The value of the first bytes, up to `count` of them. -/
@[inline] def byte : UInt8 :=
@[inline] def hold (frame : Nat) : Ram := if (m.page frame).size = 4096 then m else m.fill frame
@[inline] def page (frame : Nat) : ByteArray := m.pages.getD frame .empty
@[inline] def read (loc : Loc) : loc.Value := Bits.ofNat _ (m.number loc)
@[noinline] def fill (frame : Nat) : Ram :=
@[noinline] def setByte (x : UInt8) (pages : Std.HashMap Nat ByteArray) :
@[noinline] def unheld (m : @& Ram) (a : Nat) : UInt8 :=
attribute [irreducible] page
decreasing_by simp; omega
def blank (frame : Nat) : Bool := (m.page frame).size != 4096 && m.limit ≤ frame * 4096
def bytes (m : @& Ram) (loc : Loc) : List Byte := loc.map fun a => (m.byte a).toBitVec
def contents : Contents := .ofFn fun a => (m.byte a).toBitVec
def copy (m : @& Ram) (a size : Nat) : ByteArray := ⟨.ofFn (n := size) fun k => m.unheld (a + k)⟩
def number (m : @& Ram) (loc : Loc) : Nat :=
def of (initial : Contents) (limit : Nat) : Ram := ⟨∅, initial, limit⟩
def place (m : Ram) : Loc → List Byte → Ram
def set (x : Byte) : Ram :=
def value (bytes : List Byte) : Nat := bytes.foldr (fun x v => x.toNat + 2 ^ 8 * v) 0
def word (m : @& Ram) : (count : Nat) → Loc → UInt64
def write (bytes : Bytes) : Ram := bytes.foldl (fun m x => m.set x.1 x.2) m
def zeros : ByteArray := ⟨.replicate 4096 0⟩
end Ram
end X86.User.Runner
import Std.Data.HashMap
import X86.Proofs.Bytes
namespace Ram
namespace X86.User.Runner
structure Ram where
termination_by loc.length
theorem blank_zero (blank : m.blank (a / 4096)) : m.contents.get a = 0#8 := by
theorem byte_hold (frame) : (m.hold frame).byte a = m.byte a := by
theorem contents_hold (frame) : (m.hold frame).contents = m.contents :=
theorem contents_of {initial : Contents} {limit} (zeros : ∀ a, limit ≤ a → initial.get a = 0#8) :
theorem contents_set (x) : (m.set a x).contents = m.contents.set a x := by
theorem contents_write (bytes) : (m.write bytes).contents = m.contents.write bytes :=
theorem copy_zeros {size} (above : m.limit ≤ a) : m.copy a size = ⟨.replicate size 0⟩ := by
theorem get_copy {size k} (h : k < size) : (m.copy a size).get! k = m.unheld (a + k) := by
theorem get_set {bytes : ByteArray} {i x} (h : i < bytes.size) (j) :
theorem number_eq (loc) : m.number loc = value (m.bytes loc) := by
theorem page_fill (frame j) :
theorem place_eq (loc bytes) : m.place loc bytes = m.write (loc.zip bytes) := by
theorem read_eq (loc : Loc) : m.read loc = m.contents.read _ loc := by
theorem size_copy (size) : (m.copy a size).size = size := Array.size_ofFn
theorem size_hold (frame) : ((m.hold frame).page frame).size = 4096 := by
theorem value_append (low high) :
theorem word_eq {count} (h : count ≤ 8) (loc) :
variable (m : Ram) (a : Nat)
