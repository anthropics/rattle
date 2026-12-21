-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
module

public import X86.Proofs.Encode.Head

/-! Every head that is read can be written in no more bytes. -/

@[expose] public section
namespace X86.Encode
open Insn Decode Parser

def prefixCount (h : Head) : Nat :=
  flag (h.prefix3E || h.seg.isSome) + flag h.prefix67 + flag h.lock + flag h.prefix66 +
    flag (h.rep != .none)

def headLength (h : Head) : Nat :=
  match h.encoding with
  | .legacy => prefixCount h + (if h.rex2 then 2 else flag h.rex + min h.map 2) + 1
  | .vex => flag (h.prefix3E || h.seg.isSome) + flag h.prefix67 +
      (if h.map == 1 && !h.w && h.x == 0 && h.b == 0 then 3 else 4)
  | .evex => flag (h.prefix3E || h.seg.isSome) + flag h.prefix67 + 5

theorem length_byteIf (b c) : (byteIf b c).length = flag b := by cases b <;> rfl

theorem length_addressPrefixes (h : Head) :
    (addressPrefixes h).length = flag (h.prefix3E || h.seg.isSome) + flag h.prefix67 := by
  simp only [addressPrefixes]
  cases h.prefix3E <;> cases h.seg <;> cases h.prefix67 <;> rfl

theorem length_headBytes (h : Head) : (headBytes h).length = headLength h := by
  have := length_addressPrefixes h
  have : flag (h.rep == .rep) + flag (h.rep == .repne) = flag (h.rep != .none) := by
    cases h.rep <;> rfl
  have : ([[], [0x0F#8], [0x0F#8, 0x38#8]].getD h.map [0x0F#8, 0x3A#8]).length = min h.map 2 := by
    match h.map with
    | 0 | 1 | 2 => rfl
    | n + 3 => simp
  simp only [headBytes, headLength, escape, prefixCount]
  cases h.encoding <;>
    simp only [legacyPrefixes, legacyEscape, vexEscape, evexEscape] <;> (try split) <;>
    simp only [List.length_append, length_byteIf, List.length_cons, List.length_nil, *] <;> omega

structure Prefixed (d : Dialect) (h : Head) : Prop where
  shape : h = { Head.empty with
    lock := h.lock, prefix66 := h.prefix66, prefix67 := h.prefix67, prefix3E := h.prefix3E,
    rep := h.rep, seg := h.seg, rex := h.rex, w := h.w, r := h.r, x := h.x, b := h.b }
  bits : (h.r = 0 ∨ h.r = 8) ∧ (h.x = 0 ∨ h.x = 8) ∧ (h.b = 0 ∨ h.b = 8)
  plain : h.rex = false → h.w = false ∧ h.r = 0 ∧ h.x = 0 ∧ h.b = 0
  rex : h.rex → d.is64Bit
  seg : d.is64Bit → d.allSegments ∨ h.seg = none ∨ h.seg = some .fs ∨ h.seg = some .gs
  ds : h.seg = some .ds → h.prefix3E
  prefix3E : (d.allSegments || !d.is64Bit) → h.prefix3E → h.seg.isSome

structure Parsed (d : Dialect) (h : Head) : Prop where
  tidy : Tidy h
  valid : headValid d { h with vvvv := 0, v4 := 0 }
  vvvv : h.encoding = .legacy → h.vvvv = 0
  v4 : h.encoding ≠ .evex → h.v4 = 0
  ds : h.seg = some .ds → h.prefix3E
  prefix3E : (d.allSegments || !d.is64Bit) → h.prefix3E → h.seg.isSome

variable {d : Dialect} {h h' : Head} {bs rest : List Byte}

theorem Prefixed.step {c} (p : Prefixed d h) (e : h.withPrefix d c = some h') :
    Prefixed d h' ∧ prefixCount h' + flag h'.rex ≤ prefixCount h + flag h.rex + 1 := by
  obtain ⟨s, b, pl, r, sg, ds, p3⟩ := p
  have := flag_lt (h.prefix3E || h.seg.isSome); have := flag_lt h.prefix67; have := flag_lt h.lock
  have := flag_lt h.prefix66; have := flag_lt (h.rep != .none)
  have ft : flag true = 1 := rfl
  have ff : flag false = 0 := rfl
  have : flag (Rep.rep != .none) = 1 ∧ flag (Rep.repne != .none) = 1 := ⟨rfl, rfl⟩
  simp only [Head.withPrefix] at e
  split at e
  · rename_i c4
    have : c.bit 6 = true := by simp [bit_eq, field_eq] at c4 ⊢; omega
    cases e
    refine ⟨⟨by rw [s]; rfl, ?_, ?_, ?_, sg, ds, p3⟩, ?_⟩ <;> clear s ds p3 <;>
      simp_all [Head.withRex, field_eq, prefixCount] <;> omega
  · simp only [List.lookup] at e
    repeat' split at e
    all_goals cases e
    all_goals
      refine ⟨⟨by rw [s]; rfl, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩ <;> clear s <;>
        simp [Head.withRex, field_eq, bit_eq, prefixCount, *] <;>
        first | omega | exact sg | (intro a; simp_all)

theorem ll_lt (c : Byte) : ((c.slice 2 1).zext 2).toNat < 2 := by revert c; decide

theorem flag_true : flag true = 1 := rfl
theorem flag_false : flag false = 0 := rfl

abbrev Ends (d : Dialect) (h h' : Head) (n : Nat) (bs rest : List Byte) : Prop :=
  Parsed d h' ∧ headLength h' + flag h'.modrm.isSome + rest.length ≤
    prefixCount h + flag h.rex + n + bs.length

theorem Prefixed.legacy (p : Prefixed d h) {k c m n} (_ : k < 4) (_ : min k 2 + flag m.isSome < n)
    (e : ({ h with map := k, opcode := c, modrm := m }, bs) = (h', rest)) :
    Ends d h h' n bs rest := by
  obtain ⟨s, b, pl, r, sg, ds, p3⟩ := p
  rw [s] at e
  clear s
  cases e
  refine ⟨⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ds, p3⟩, ?_⟩ <;>
    clear ds p3 <;>
    cases h64 : d.is64Bit <;>
    simp_all [Head.empty, headValid, escapeValid,
      noEvexFields, headLength, prefixCount, or_assoc,
      flag_false] <;>
    first | omega | (split <;> omega)

theorem feed_required {α ok} {k : Unit → Parser α} {x}
    (e : (Parser.require ok >>= k).feed bs = some x) : ok = true ∧ (k ()).feed bs = some x := by
  cases ok <;> simp_all [feed_bind', feed_require]

theorem feed_next {α} {k : Byte → Parser α} {x} (e : (Parser.byte >>= k).feed bs = some x) :
    ∃ b r, bs = b :: r ∧ (k b).feed r = some x := by
  cases bs; · cases e
  exact ⟨_, _, rfl, e⟩

theorem Prefixed.rex2 (p : Prefixed d h) (a : d.apx) (e : h.rex2From.feed bs = some (h', rest)) :
    Ends d h h' 1 bs rest := by
  have := long_of_apx a
  obtain ⟨s, b, pl, r, sg, ds, p3⟩ := p
  rw [s] at e
  clear s
  replace e := feed_required e; obtain ⟨_, e⟩ := e
  replace e := feed_next e; obtain ⟨x, _, rfl, e⟩ := e
  replace e := feed_next e; obtain ⟨c, _, rfl, e⟩ := e
  replace e := feed_required e; obtain ⟨al, e⟩ := e
  rw [feed_pure] at e
  cases e
  refine ⟨⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ds, p3⟩, ?_⟩ <;>
