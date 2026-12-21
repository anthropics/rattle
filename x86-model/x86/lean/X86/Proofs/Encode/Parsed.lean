



























        cases h64 : d.is64Bit <;> simp_all
        first | omega | exact sg | (intro a; simp_all)
        have := @hasVex_of_64 d
        simp [Head.withRex, field_eq, bit_eq, prefixCount, *] <;>
      (if h.map == 1 && !h.w && h.x == 0 && h.b == 0 then 3 else 4)
      (try simp only [field_eq, inverted_eq]) <;> first | omega | (split <;> omega) | skip
      by simp [Head.empty], by simp [Head.empty], by simp [Head.empty]⟩ e
      dsimp only [Head.vexOrEvex] at e
      exact p.evex v n e
      exact p.legacy (by omega) (by simp [m0, flag]) (Option.some.inj e)
      exact p.legacy (by omega) (by simp [m0, flag]) (Option.some.inj e)
      flag_false, Bits.toNat] <;>
      flag_false] <;>
      flag_false] <;>
      flag_false] <;>
      flag_false] <;>
      have := ih this.1 e
      have n : h.rex = false ∧ h.prefix66 = false ∧ h.lock = false ∧ h.rep = .none := by simp_all
      headLength, prefixCount, field_eq, inverted_eq, vectorMaps, bit_eq, or_assoc,
      noEvexFields, headLength, prefixCount, field_eq, bit_eq, or_assoc,
      noEvexFields, headLength, prefixCount, field_eq, inverted_eq, or_assoc,
      noEvexFields, headLength, prefixCount, field_eq, inverted_eq, vectorMaps, bit_eq, or_assoc,
      noEvexFields, headLength, prefixCount, or_assoc,
      prefixCount h + flag h.rex + bs.length := by
      refine ⟨⟨by rw [s]; rfl, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩ <;> clear s <;>
      rw [feed_pure] at e
      rw [feed_pure] at e
      simp [Head.empty, Head.withPayload, Head.asLegacy, m4, n] <;>
      simp [this.1]; have := this.2; omega
      simp [this.1]; omega
      simp_all [Head.withRex, field_eq, prefixCount] <;> omega
      split at e
      split at e; · exact p.vex2 v n e
      split at e; · exact p.vex3 v n e
      · simp only [rejectPrefix] at e; split at e <;> simp [feed_bind', Parser.feed] at e
    (addressPrefixes h).length = flag (h.prefix3E || h.seg.isSome) + flag h.prefix67 := by
    (e : (Parser.require ok >>= k).feed bs = some x) : ok = true ∧ (k ()).feed bs = some x := by
    (e : ({ h with map := k, opcode := c, modrm := m }, bs) = (h', rest)) :
    all_goals
    all_goals
    all_goals cases e
    any_goals (replace e := feed_next e; obtain ⟨x, _, rfl, e⟩ := e; apply more)
    apply more
    apply more
    cases bs; · cases e
    cases e
    cases e <;> refine ⟨⟨?_, ?_, ?_, ?_, ds, p3⟩, ?_⟩ <;> clear ds p3
    cases h.rep <;> rfl
    cases h64 : d.is64Bit <;>
    cases h64 : d.is64Bit <;>
    cases h64 : d.is64Bit <;>
    cases h64 : d.is64Bit <;>
    cases h64 : d.is64Bit <;> cases ha : d.apx <;>
    clear ds p3 <;>
    clear ds p3 <;>
    clear ds p3 <;>
    clear ds p3 <;>
    Ends d h h' 1 bs rest := by
    Ends d h h' 1 bs rest := by
    Ends d h h' n bs rest := by
    exact p.legacy (by omega) (by simp [m0, flag]) (Option.some.inj e)
    first | omega | (split <;> omega)
    first | omega | (split <;> omega)
    first | omega | (split <;> omega)
    first | omega | (split <;> omega)
    flag (h.rep != .none)
    fun e => ⟨e.1, by have := e.2; simp; omega⟩
    have : c.bit 6 = true := by simp [bit_eq, field_eq] at c4 ⊢; omega
    lock := h.lock, prefix66 := h.prefix66, prefix67 := h.prefix67, prefix3E := h.prefix3E,
    match h.map with
    Parsed d h ∧ headLength h + flag h.modrm.isSome + rest.length ≤ bs.length := by
    Parsed d h' ∧ headLength h' + flag h'.modrm.isSome + rest.length ≤
    prefixCount h + flag h.rex + n + bs.length
    Prefixed d h' ∧ prefixCount h' + flag h'.rex ≤ prefixCount h + flag h.rex + 1 := by
    Prefixed.parse (h := .empty) ⟨rfl, by decide, by decide, by simp [Head.empty],
    refine Tidy.mk ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
    refine ⟨⟨by rw [s]; rfl, ?_, ?_, ?_, sg, ds, p3⟩, ?_⟩ <;> clear s ds p3 <;>
    rep := h.rep, seg := h.seg, rex := h.rex, w := h.w, r := h.r, x := h.x, b := h.b }
    repeat' split at e
    repeat' split at e
    rw [parse_cons] at e
    simp at m4
    simp only [legacyPrefixes, legacyEscape, vexEscape, evexEscape] <;> (try split) <;>
    simp only [List.length_append, length_byteIf, List.length_cons, List.length_nil, *] <;> omega
    simp_all [Head.empty, Head.withPayload, Head.asLegacy, headValid, escapeValid,
    simp_all [Head.empty, Head.withPayload, headValid, escapeValid,
    simp_all [Head.empty, Head.withRex, headValid, escapeValid,
    simp_all [Head.empty, headValid, escapeValid,
    simp_all [Head.empty, headValid, escapeValid,
    split at e
    split at e
    try omega
    | 0 | 1 | 2 => rfl
    | n + 3 => simp
    · have := p.opcode e
    · have := p.step ‹_›
    · have v : d.mode.hasVex = true ∧ (d.is64Bit = true ∨ x.field 6 2 = 3) := by
    · split at e; · simp [Parser.feed] at e
    ∃ b r, bs = b :: r ∧ (k b).feed r = some x := by
  (n : h.rex = false ∧ h.prefix66 = false ∧ h.lock = false ∧ h.rep = .none)
  (v : d.mode.hasVex = true ∧ (d.is64Bit = true ∨ x.field 6 2 = 3))
  all_goals
  any_goals
  bits : (h.r = 0 ∨ h.r = 8) ∧ (h.x = 0 ∨ h.x = 8) ∧ (h.b = 0 ∨ h.b = 8)
  cases bs; · cases e
  cases e
  cases e
  cases e
  cases e
  cases h.encoding <;>
  cases h.prefix3E <;> cases h.seg <;> cases h.prefix67 <;> rfl
  cases m4 : x.field 0 3 == 4 <;> simp only [m4, if_true, if_false, Bool.false_eq_true] at e <;>
  cases ok <;> simp_all [feed_bind', feed_require]
  clear s
  clear s
  clear s
  clear s
  clear s
  ds : h.seg = some .ds → h.prefix3E
  ds : h.seg = some .ds → h.prefix3E
  exact ⟨_, _, rfl, e⟩
  flag (h.prefix3E || h.seg.isSome) + flag h.prefix67 + flag h.lock + flag h.prefix66 +
  have : ([[], [0x0F#8], [0x0F#8, 0x38#8]].getD h.map [0x0F#8, 0x3A#8]).length = min h.map 2 := by
  have : flag (h.rep == .rep) + flag (h.rep == .repne) = flag (h.rep != .none) := by
  have : flag (Rep.rep != .none) = 1 ∧ flag (Rep.repne != .none) = 1 := ⟨rfl, rfl⟩
  have := @long_of_apx d
  have := flag_lt (h.prefix3E || h.seg.isSome); have := flag_lt h.prefix67; have := flag_lt h.lock
  have := flag_lt h.prefix66; have := flag_lt (h.rep != .none)
  have := length_addressPrefixes h
  have := ll_lt q; have := x.isLt
  have := ll_lt x; have := x.isLt
  have := long_of_apx a
  have := x.isLt; have := q.isLt
  have ff : flag false = 0 := rfl
  have ft : flag true = 1 := rfl
  have m0 : h.map = 0 ∧ h.modrm = none := by rw [p.shape]; exact ⟨rfl, rfl⟩
  have more : ∀ {n b bs}, Ends d h h' (n + 1) bs rest → Ends d h h' n (b :: bs) rest :=
  induction n generalizing h bs with
  match h.encoding with
  obtain ⟨s, b, pl, r, sg, ds, p3⟩ := p
  obtain ⟨s, b, pl, r, sg, ds, p3⟩ := p
  obtain ⟨s, b, pl, r, sg, ds, p3⟩ := p
  obtain ⟨s, b, pl, r, sg, ds, p3⟩ := p
  obtain ⟨s, b, pl, r, sg, ds, p3⟩ := p
  obtain ⟨s, b, pl, r, sg, ds, p3⟩ := p
  Parsed d h' ∧ headLength h' + flag h'.modrm.isSome + rest.length ≤
  plain : h.rex = false → h.w = false ∧ h.r = 0 ∧ h.x = 0 ∧ h.b = 0
  prefix3E : (d.allSegments || !d.is64Bit) → h.prefix3E → h.seg.isSome
  prefix3E : (d.allSegments || !d.is64Bit) → h.prefix3E → h.seg.isSome
  refine ⟨⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ds, p3⟩, ?_⟩ <;>
  refine ⟨⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ds, p3⟩, ?_⟩ <;>
  refine ⟨⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ds, p3⟩, ?_⟩ <;>
  refine ⟨⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ds, p3⟩, ?_⟩ <;>
  replace e := feed_next e; obtain ⟨c, _, rfl, e⟩ := e
  replace e := feed_next e; obtain ⟨c, _, rfl, e⟩ := e
  replace e := feed_next e; obtain ⟨c, _, rfl, e⟩ := e
  replace e := feed_next e; obtain ⟨c, _, rfl, e⟩ := e
  replace e := feed_next e; obtain ⟨q, _, rfl, e⟩ := e
  replace e := feed_next e; obtain ⟨q, _, rfl, e⟩ := e
  replace e := feed_next e; obtain ⟨x, _, rfl, e⟩ := e
  replace e := feed_next e; obtain ⟨z, _, rfl, e⟩ := e
  replace e := feed_required e; obtain ⟨_, e⟩ := e
  replace e := feed_required e; obtain ⟨_, e⟩ := e
  replace e := feed_required e; obtain ⟨_, e⟩ := e
  replace e := feed_required e; obtain ⟨_, e⟩ := e
  replace e := feed_required e; obtain ⟨al, e⟩ := e
  rex : h.rex → d.is64Bit
  rw [feed_pure] at e
  rw [feed_pure] at e
  rw [feed_pure] at e
  rw [feed_pure] at e
  rw [s] at e
  rw [s] at e
  rw [s] at e
  rw [s] at e
  rw [s] at e
  seg : d.is64Bit → d.allSegments ∨ h.seg = none ∨ h.seg = some .fs ∨ h.seg = some .gs
  shape : h = { Head.empty with
  simp only [addressPrefixes]
  simp only [Head.withPrefix] at e
  simp only [headBytes, headLength, escape, prefixCount]
  simpa [prefixCount, Head.empty, flag] using
  split at e
  split at e
  split at e
  split at e; · exact p.rex2 (by simp_all) e
  tidy : Tidy h
  unfold Head.opcodeFrom at e
  v4 : h.encoding ≠ .evex → h.v4 = 0
  valid : headValid d { h with vvvv := 0, v4 := 0 }
  vvvv : h.encoding = .legacy → h.vvvv = 0
  | .evex => flag (h.prefix3E || h.seg.isSome) + flag h.prefix67 + 5
  | .legacy => prefixCount h + (if h.rex2 then 2 else flag h.rex + min h.map 2) + 1
  | .vex => flag (h.prefix3E || h.seg.isSome) + flag h.prefix67 +
  | succ n ih =>
  | zero => cases bs <;> cases e
  · rename_i c4
  · replace e := feed_next e; obtain ⟨x, _, rfl, e⟩ := e
  · replace e := feed_next e; obtain ⟨x, _, rfl, e⟩ := e
  · rw [feed_pure] at e
  · simp only [List.lookup] at e
-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-! Every head that is read can be written in no more bytes. -/
@[expose] public section
abbrev Ends (d : Dialect) (h h' : Head) (n : Nat) (bs rest : List Byte) : Prop :=
def headLength (h : Head) : Nat :=
def prefixCount (h : Head) : Nat :=
end X86.Encode
include p v n
module
namespace X86.Encode
omit p v n
omit v n in
open Insn Decode Parser
public import X86.Proofs.Encode.Head
structure Parsed (d : Dialect) (h : Head) : Prop where
structure Prefixed (d : Dialect) (h : Head) : Prop where
theorem feed_next {α} {k : Byte → Parser α} {x} (e : (Parser.byte >>= k).feed bs = some x) :
theorem feed_required {α ok} {k : Unit → Parser α} {x}
theorem flag_false : flag false = 0 := rfl
theorem flag_true : flag true = 1 := rfl
theorem length_addressPrefixes (h : Head) :
theorem length_byteIf (b c) : (byteIf b c).length = flag b := by cases b <;> rfl
theorem length_headBytes (h : Head) : (headBytes h).length = headLength h := by
theorem ll_lt (c : Byte) : ((c.slice 2 1).zext 2).toNat < 2 := by revert c; decide
theorem parsed {n} (e : (Head.parse d n .empty).feed bs = some (h, rest)) :
theorem Prefixed.evex (e : (h.evex d x).feed bs = some (h', rest)) : Ends d h h' 2 bs rest := by
theorem Prefixed.legacy (p : Prefixed d h) {k c m n} (_ : k < 4) (_ : min k 2 + flag m.isSome < n)
theorem Prefixed.opcode {c} (e : (h.opcodeFrom d c).feed bs = some (h', rest)) :
theorem Prefixed.parse {n} (p : Prefixed d h) (e : (Head.parse d n h).feed bs = some (h', rest)) :
theorem Prefixed.rex2 (p : Prefixed d h) (a : d.apx) (e : h.rex2From.feed bs = some (h', rest)) :
theorem Prefixed.step {c} (p : Prefixed d h) (e : h.withPrefix d c = some h') :
theorem Prefixed.vex2 (e : (h.vex2 x).feed bs = some (h', rest)) : Ends d h h' 2 bs rest := by
theorem Prefixed.vex3 (e : (h.vex3 d x).feed bs = some (h', rest)) : Ends d h h' 2 bs rest := by
variable {d : Dialect} {h h' : Head} {bs rest : List Byte}
variable {x : Byte} (p : Prefixed d h)
