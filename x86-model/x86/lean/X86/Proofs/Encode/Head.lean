
































        (Nat.mod_lt (h.b / 8) (by decide))
        (Nat.mod_lt (h.r / 8) (by decide)) _ (Nat.mod_lt (h.x / 8) (by decide)) _
        (Nat.mod_lt (h.x4 / 16) (by decide)) _ (Nat.mod_lt (h.b / 16) (by decide)) h.w _
        opcode := h.opcode } : Head) = h := by
        rex := true, rex2 := true, map := p.field 7 1, r := 8 * p.field 2 1 + 16 * p.field 6 1,
        x4 := 16 * p.field 5 1, b := 8 * p.field 0 1 + 16 * p.field 4 1,
      ([[], [0x0F#8], [0x0F#8, 0x38#8]].getD h.map [0x0F#8, 0x3A#8] ++ h.opcode :: bs) =
      0x0F].contains c && (not64 || c / 16 != 4 && c != 0xD5)
      apply Head.ext'
      apply Head.ext'
      bit_eq, List.lookup]
      clear hp
      constructor <;> intro e <;> simp [e, startsOpcode] at s
      exact e
      exact ⟨bit_byte (by show _ = 1; omega), bit_byte (by omega), by omega, by omega, by omega⟩
      feed_bind', feed_byte, feed_pure, prefixesOf, Head.empty, Head.vex2, feed_ite, this, v,
      feed_bind', feed_byte, feed_pure, prefixesOf, Head.empty, Head.vex3, feed_ite, feed_require,
      feed_bind', feed_byte, feed_pure, this]
      feed_bind', feed_byte, feed_pure]
      feed_byte, feed_pure, short, f]
      have k := rex2_byte h.map v'.1.2 _ (Nat.mod_lt (h.r / 16) (by decide)) _
      Head.rex2From, feed_bind', feed_byte, feed_pure, feed_require, Head.withRex, this, v', nr]
      Head.vexOrEvex]
      Head.withPayload, Head.vexOrEvex, *]
      ll_byte (by omega)⟩
      omega
      p.field 1 1 = f ∧ p.field 0 1 = g ∧ p.bit 3 = w := by
      p.field 3 1 = f := by simp only [inverted_byte, field_byte]; omega
      rw [withSeg (by simpa [s] using off p) (by intro a; simp_all [headValid])]
      simp [Head.withPrefix, this, v]
      simp [legacyOf, prefixesOf, Head.empty, Head.withRex, *]
      simp [legacyOf, prefixesOf, Head.empty, Head.withRex, field_byte, wrxb, bit3, *]
      simp [rex, c] at v l
      simp only [hp] at k
      simp only [notRxb, field_byte, bit3]; cases long; simp [*]; right; omega
      simp only [notRxb, field_byte]; omega
      simp only [vvvvByte, field_byte, bit3]; cases long; simp [*]; right; omega
      simp_all [legacyOf, prefixesOf, Head.empty]
      some (h, bs) := by
      some ({ h with modrm := some m }, bs) := by
      some ({ h with opcode := c, modrm := some m }, bs) := by
    ![0xF0, 0xF2, 0xF3, 0x66, 0x67, 0x64, 0x65, 0x26, 0x2E, 0x36, 0x3E, 0xC4, 0xC5, 0x62,
    (b := h.prefix67) (by intro e; simp [Head.withPrefix, prefixesOf, e, field_eq]; rfl)
    (by intro e; simp [prefixesOf, e]) e
    (byte n).slice lo len = x := BitVec.eq_of_toNat_eq ((field_byte ..).trans e)
    (e : (Head.parse d n (prefixesOf h)).feed bs = some x) :
    (e : (Head.parse d n h').feed bs = some x) :
    (e : h.encoding = .legacy) (map : h.map = 0)
    (e) (_ : e < 2) (f) (_ : f < 2) (g) (_ : g < 2) :
    (h.rex = false → h.w = false ∧ h.r = 0 ∧ h.x = 0 ∧ h.b = 0) ∧
    (h.rex2 = false → h.r < 16 ∧ h.b < 16 ∧ h.x4 = 0)
    (Head.parse d (n + 1) h).feed (byteIf b c ++ bs) = some x := by
    (Head.parse d (n + 1) h).feed bs = some x := by
    (Head.parse d (n + 2) .empty).feed (addressPrefixes h ++ bs) = some x := by
    (Head.parse d (n + 4) (prefixesOf h)).feed (legacyPrefixes h ++ bs) = some x := by
    (Head.parse d 1 (prefixesOf h)).feed (evexEscape h ++ h.opcode :: bs) = some (h, bs) := by
    (Head.parse d 1 (prefixesOf h)).feed (vexEscape h ++ h.opcode :: bs) = some (h, bs) := by
    (Head.parse d 1 h).feed (c :: m :: bs) =
    (Head.parse d 1 { h with map := 0, opcode := 0#8 }).feed
    (Head.parse d 2 (legacyOf h)).feed (legacyEscape h ++ h.opcode :: bs) = some (h, bs) := by
    (Head.parse d m h).feed bs = some x := by
    (Head.parse d maxLength .empty).feed (headBytes h ++ bs) = some (h, bs) := by
    (Head.parse d maxLength .empty).feed (headBytes h ++ m :: bs) =
    (m' : h.modrm = none) :
    (m' : h.modrm = none) :
    (m' : h.modrm = none) :
    (m) (_ : m < 8) :
    (Nat.mod_lt (h.b / 16) (by decide)) _ mp
    (Nat.mod_lt (h.b / 8) (by decide)) _ (Nat.mod_lt (h.r / 16) (by decide)) _
    (o : c = 0xC4#8 ∨ c = 0xC5#8 ∨ c = 0x62#8) (f : m.field 6 2 ≠ 3) :
    (o : h.opcode = 0xC4#8 ∨ h.opcode = 0xC5#8 ∨ h.opcode = 0x62#8)
    (o : startsOpcode (!d.is64Bit) .legacy h.map h.opcode.toNat)
    (o : startsOpcode (!d.is64Bit) h.encoding h.map h.opcode.toNat)
    (off : h.prefix3E = false → h.seg ≠ some .ds)
    (off : h.prefix3E = false → h.seg ≠ some .ds) (f : m.field 6 2 ≠ 3) :
    (off : h.prefix3E = false → h.seg ≠ some .ds) (m : h.modrm = none) :
    (on : h.prefix3E → h.seg = if d.allSegments || !d.is64Bit then some .ds else none)
    (on : h.prefix3E → h.seg = if d.allSegments || !d.is64Bit then some .ds else none)
    (on : h.prefix3E → h.seg = if d.allSegments || !d.is64Bit then some .ds else none)
    (parse_legacyPrefixes (n := 9) (parse_le (n := 1) (by decide) ?_))
    apply Head.ext'
    apply Head.ext'
    cases bs; · cases e
    cases h64 : d.is64Bit <;> simp_all
    cases h64 : d.is64Bit <;> simp_all
    cases r <;> simp_all [Head.withPrefix, field_eq, prefixesOf, Head.withRex, Head.empty,
    exact e
    exact Head.ext' (by simp [m])
    exact Head.ext' (by simp [m])
    exact parse_legacyPrefixes (n := 9) (parse_le (by decide) (parse_legacy t v e o m))
    feed_bind', feed_byte, feed_pure, prefixesOf, Head.empty, Head.evex, feed_ite, feed_require,
    generalize h.rep = r at *
    generalize hp : byte _ = p
    h.modrm = h'.modrm) : h = h' := by cases h; cases h'; simp_all
    h.prefix3E = h'.prefix3E ∧ h.rep = h'.rep ∧ h.seg = h'.seg ∧ h.encoding = h'.encoding ∧
    h.rex = h'.rex ∧ h.rex2 = h'.rex2 ∧ h.w = h'.w ∧ h.r = h'.r ∧ h.x = h'.x ∧ h.b = h'.b ∧
    h.withPrefix d c = none ∧ h.opcodeFrom d c = pure { h with opcode := c } := by
    h.x4 = h'.x4 ∧ h.vvvv = h'.vvvv ∧ h.v4 = h'.v4 ∧ h.pp = h'.pp ∧ h.ll = h'.ll ∧ h.aaa = h'.aaa ∧
    h.z = h'.z ∧ h.evexB = h'.evexB ∧ h.nd = h'.nd ∧ h.map = h'.map ∧ h.opcode = h'.opcode ∧
    have : ({ (legacyOf h).withRex p with
    have : d.is64Bit = true ∨ (vvvvByte h (1 - bit3 h.r) h.ll.toNat).field 6 2 = 3 := by
    have : h.map ∈ vectorMaps := by simp [vectorMaps]; omega
    have := c.isLt
    have mp : (byte (notRxb h + h.map)).field 0 5 = h.map := by
    have nr : (legacyOf h).rex = false := rfl
    have v' := v.1.2
    Head.empty.withPrefix d (segPrefix s) = some { Head.empty with seg := some s } := by
    Head.withPayload, Head.vexOrEvex, *]
    intro e
    intro k lt ne; simp; rintro rfl; simp at ne; omega
    inverted (byte n) lo len = (255 - n % 256) / 2 ^ lo % 2 ^ len := by
    inverted p 7 1 = a ∧ inverted p 6 1 = b ∧ inverted p 5 1 = c ∧ inverted p 4 1 = e ∧
    let p := byte (128 * (1 - a) + 64 * (1 - b) + 32 * (1 - c) + 16 * (1 - e) + 8 * f + m)
    let p := byte (128 * m + 64 * a + 32 * b + 16 * c + (8 * flag w + 4 * e + 2 * f + g))
    match h.withPrefix d c with
    p.field 7 1 = m ∧ p.field 6 1 = a ∧ p.field 5 1 = b ∧ p.field 4 1 = c ∧ p.field 2 1 = e ∧
    parse_byteIf (h' := { legacyOf h with rep := .none }) ?_ ?_ <|
    parse_byteIf (h' := { legacyOf h with rep := if h.rep == .rep then .rep else .none }) ?_ ?_ <|
    parse_byteIf ?_ ?_ e
    rcases s.2 with s | s
    rcases s.2 with s | s <;> simp_all [field_eq, Bits.toNat]; omega
    rcases v.1.2 with a | a; simp [*]
    rcases v.1.2 with a | a; simp [*]
    refine parse_byteIf ?_ ?_ (parse_escape l.2.1 o) <;> intro rex
    refine ⟨bit_byte (by omega), by omega, by omega, ?_, by omega, pp_byte (by omega),
    refine ⟨by omega, by omega, pp_byte (by omega), ll_byte (by omega)⟩
    right; rw [← hq]; exact bit_byte (by show _ = 1; omega)
    rw [List.append_assoc]
    rw [parse_cons] at e ⊢
    rw [with3E, ← on p]
    seg := if d.allSegments || !d.is64Bit then some .ds else none, prefix3E := true } := by
    simp [c] at v'
    simp [m, parse_cons, Head.withPrefix, field_eq, List.lookup, Head.opcodeFrom, Head.escape,
    simp [m, parse_cons, Head.withPrefix, field_eq, List.lookup, Head.opcodeFrom, Head.escape,
    simp [parse_cons, Head.withPrefix, field_eq (0xC4#8), List.lookup, Head.opcodeFrom, Head.vector,
    simp [parse_cons, Head.withPrefix, field_eq (0xC5#8), List.lookup, Head.opcodeFrom, Head.vector,
    simp [parse_cons, Head.withPrefix, field_eq (0xD5#8), List.lookup, Head.opcodeFrom,
    simp [parse_cons, Head.withPrefix, List.lookup, Head.opcodeFrom, Head.vector, feed_bind',
    simp [vvvvByte, inverted_byte, bit3, *]
    simp [vvvvByte, inverted_byte, bit3, notRxb, *]
    simp [← hp, field_byte, vectorMaps, a]; right; omega
    simp at c
    simp only [Head.withRex] at this
    simp only [legacyOf]
    simp only [wrxb, bit3, bit4] at hp
    simp only [← hp, field_byte]; cases long; simp [*]; right; omega
    split <;> simp_all <;> omega
    split at e
    split; omega; simp_all
    split; omega; simp_all
    | none => (h.opcodeFrom d c).feed bs := by
    | some h' => (Head.parse d n h').feed bs
    · apply Head.ext'
    · exact e
    · exact ih e
    · exact parse_more e
    · have : (byte (64 + wrxb h)).field 4 4 = 4 := by simp only [field_byte, wrxb, bit3]; omega
    · refine Eq.trans (parse_cons _) ?_
    · simp [Dialect.apx, s]
    · simp [ne _ _ s.2]
  all_goals
  all_goals
  apply BitVec.eq_of_toNat_eq
  apply Head.ext'
  apply Head.ext'
  b : h.b % 8 = 0 ∧ h.b < 32
  by_cases m4 : h.map = 4 <;> simp_all [Head.asLegacy]
  cases b
  cases b <;> simp_all [bit_eq, byte, flag]
  cases d.is64Bit <;> cases d.allSegments <;> rfl
  cases long <;> cases all <;> cases s <;> first | rfl | simp at ds v
  cases p : h.prefix3E <;> rw [p] at e
  clear k
  congr 2
  else if map == 0 then
  else map != 1 || c != 0x38 && c != 0x3A
  exact ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, bit_byte (by omega)⟩
  generalize d.is64Bit = long, d.allSegments = all at *
  generalize hp : byte (notRxb h + _ + _ + _) = p
  generalize hq : vvvvByte .. = q
  generalize hz : byte (128 * _ + _ + _ + _ + _) = z
  have : (c == 0xD5#8 && d.apx) = false := by
  have : (if d.is64Bit then 8 * inverted p 5 1 else 0) + 16 * p.field 3 1 = h.b := by
  have : (if d.is64Bit then 8 * inverted p 7 1 + 16 * inverted p 4 1 else 0) = h.r := by
  have : 16 * inverted q 2 1 = h.x4 := by rw [← hq, inverted_byte]; omega
  have : 16 * inverted z 3 1 = h.v4 := by rw [← hz, inverted_byte]; omega
  have : 8 * inverted p 6 1 = h.x := by omega
  have : d.apx = true ∨ d.cpu.has .avx512f = true ∧ p.field 0 4 ∈ vectorMaps := by
  have : d.apx = true ∨ q.bit 2 = true := by
  have : d.is64Bit = true ∨ p.field 6 2 = 3 := by
  have : h.map = 0 ∨ h.map = 1 ∨ h.map = 2 ∨ h.map = 3 := by omega
  have : inverted q 3 4 = h.vvvv := by rw [← hq, inverted_byte]; omega
  have : legacyEscape h = [] := by simp [legacyEscape, byteIf, map, v']
  have : MandatoryPrefix.ofBits (q.slice 0 2) = h.pp := hq ▸ pp_byte (by omega)
  have : p.field 0 3 = h.map := by simp only [← hp, field_byte]; omega
  have : q.bit 7 = h.w := hq ▸ bit_byte (by omega)
  have : z.bit 4 = (h.evexB || h.nd) := hz ▸ bit_byte (by omega)
  have : z.bit 7 = h.z := hz ▸ bit_byte (by omega)
  have : z.slice 0 3 = h.aaa := hz ▸ slice_byte (by simp only [Bits.toNat]; omega)
  have : z.slice 5 2 = h.ll := hz ▸ slice_byte (by simp only [Bits.toNat]; omega)
  have : ¬(d.is64Bit = true ∧ c.field 4 4 = 4) := by
  have := field_byte n 2 1
  have := flag_lt h.w
  have := flag_lt h.w; have := pp_lt h.pp
  have := flag_lt h.w; have := pp_lt h.pp; have := flag_lt h.z; have := flag_lt (h.evexB || h.nd)
  have := flag_lt w
  have := h.ll.isLt; have := h.aaa.isLt
  have e := parse_byteIf (h := { prefixesOf h with prefix67 := false }) (c := 0x67#8)
  have k := evex_first _ (Nat.mod_lt (h.r / 8) (by decide)) _ (Nat.mod_lt (h.x / 8) (by decide)) _
  have l := t.legacy e
  have long : d.is64Bit = true ∨ h.r = 0 ∧ h.x = 0 ∧ h.b = 0 ∧ h.vvvv < 8 := by
  have long : d.is64Bit = true ∨ h.r = 0 ∧ h.x = 0 ∧ h.b = 0 ∧ h.vvvv < 8 := by
  have ne : ∀ k : Nat, k < 256 → c.toNat ≠ k → (c == BitVec.ofNat 8 k) = false := by
  have v' := v
  if e != .legacy then map != 0
  induction le with
  induction n generalizing h bs with
  legacy : h.encoding = .legacy → h.pp = .np ∧ h.map < 4 ∧
  map : h.map < 8
  map4 : h.map = 4 → h.rex ∧ h.prefix66 = (h.pp == .p66) ∧ h.rep = h.pp.rep
  obtain ⟨r, x, b, x4, vv, v4, mp, r2, -, -, m4, vec⟩ := t
  obtain ⟨r, x, b, x4, vv, v4, mp, r2, -, vx, -, vec⟩ := t
  obtain ⟨r, x, b, x4, vv, v4, mp, r2, l, -⟩ := t
  r : h.r % 8 = 0 ∧ h.r < 32
  rcases o with rfl | rfl | rfl <;>
  rcases this with m | m | m | m <;> rw [m] at s
  refine parse_address (n := 13) v on off
  refine parse_address (n := 13) v on off ?_
  refine parse_byteIf (h' := { prefixesOf h with lock := h.lock }) ?_ ?_ <|
  revert e; simp only [Dialect.is64Bit]; cases d.mode <;> decide
  rex2 : h.rex2 → h.rex ∧ h.encoding = .legacy
  rw [parse_vectorByte short o f]
  rw [slice_byte (x := Bits.ofNat 2 (ppBits p)) (by simp; omega)]; cases p <;> rfl
  simp [*]
  simp [Bits.zext, this, Bits.toNat] at *; omega
  simp [headValid, escapeValid, e] at v vec r2
  simp [headValid, escapeValid, noEvexFields, e, short, Dialect.apx] at v'
  simp [headValid, escapeValid, noEvexFields, e] at v l r2
  simp [headValid, escapeValid, noEvexFields, e] at v vx vec r2
  simp [inverted_eq, byte]
  simp [parse_cons, Head.withPrefix, field_eq (0x62#8), List.lookup, Head.opcodeFrom, Head.vector,
  simp [startsOpcode] at s
  simp only [addressPrefixes, List.append_assoc, prefixesOf] at e ⊢
  simp only [Bits.field] at this
  simp only [field_byte]
  simp only [Head.parse, feed_bind', feed_byte, Option.bind_some]; split <;> simp [*]
  simp only [Head.withPrefix, Head.opcodeFrom, List.lookup, this]
  simp only [Head.withPrefix]
  simp only [Head.withPrefix]
  simp only [headBytes, List.append_assoc, List.cons_append, List.nil_append, escape, e, this]
  simp only [headBytes, List.append_assoc, List.cons_append, List.nil_append, escape]
  simp only [hp] at k
  simp only [legacyPrefixes, List.append_assoc]
  simp only [notRxb, vvvvByte, bit3, bit4, Bits.toNat] at hp hq hz
  simp_all [legacyOf, prefixesOf, Head.empty]
  split
  split
  split <;> rename_i e <;> rw [e] at o
  unfold evexEscape
  unfold legacyEscape
  unfold vexEscape
  v4 : h.v4 = 0 ∨ h.v4 = 16
  vector : h.encoding ≠ .legacy → h.map ≠ 4 → h.rex = false ∧ h.prefix66 = false ∧ h.rep = .none
  vex : h.encoding = .vex → h.map ≠ 4
  vvvv : h.vvvv < 16
  x : h.x = 0 ∨ h.x = 8
  x4 : h.x4 = 0 ∨ h.x4 = 16
  { Head.empty with seg := h.seg, prefix3E := h.prefix3E, prefix67 := h.prefix67 }
  { prefixesOf h with lock := h.lock, prefix66 := h.prefix66, rep := h.rep }
  | refl => exact e
  | step _ ih => exact parse_more ih
  | succ n ih =>
  | zero => cases bs <;> cases e
  · cases s : h.seg <;> rw [s] at e
  · exact parse_le (by decide) (parse_evex t v e (by simpa [startsOpcode] using o) m)
  · exact parse_le (by decide) (parse_vex t v e (by simpa [startsOpcode] using o) m)
  · exact parse_more (off rfl ▸ e)
  · have : d.is64Bit = true ∨ (byte (notRxb h + h.map)).field 6 2 = 3 := by
  · have : h.opcode ≠ 0x38#8 ∧ h.opcode ≠ 0x3A#8 := by
  · refine Eq.trans (parse_cons _) ?_
  · rename_i c
  · rename_i c
  · rename_i c
  · rw [List.append_assoc]
  · simp [byteIf, parse_cons, on, e]
  · simp [m, parse_cons, notPrefix s, feed_pure]; exact Head.ext' (by simp [m])
-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-! Prefixes and opcodes, written and read. -/
/-- LES, LDS and BOUND: the head includes the ModRM byte. -/
/-- The byte is read as an opcode. -/
/-- What holds of every head that is read or written. -/
@[expose] public section
def legacyOf (h : Head) : Head :=
def prefixesOf (h : Head) : Head :=
def startsOpcode (not64 : Bool) (e : Encoding) (map c : Nat) : Bool :=
end X86.Encode
module
namespace X86.Encode
open Insn Decode Parser
public import X86.Proofs.Encode.Feed
structure Tidy (h : Head) : Prop where
theorem bit_byte {n i b} (e : n % 256 / 2 ^ i % 2 = flag b) : (byte n).bit i = b := by
theorem evex_first (a) (_ : a < 2) (b) (_ : b < 2) (c) (_ : c < 2) (e) (_ : e < 2) (f) (_ : f < 2)
theorem flag_lt (b) : flag b < 2 := by cases b <;> decide
theorem hasVex_of_64 (e : d.is64Bit = true) : d.mode.hasVex = true := by
theorem Head.ext' (e : h.lock = h'.lock ∧ h.prefix66 = h'.prefix66 ∧ h.prefix67 = h'.prefix67 ∧
theorem inverted_byte (n lo len) :
theorem ll_byte {n} {l : Bits 2} (e : n / 4 % 2 = l.toNat) : ((byte n).slice 2 1).zext 2 = l := by
theorem long_of_apx (e : d.apx = true) : d.is64Bit = true := by simp_all [Dialect.apx]
theorem notPrefix {c : Byte} (s : startsOpcode (!d.is64Bit) .legacy 0 c.toNat) :
theorem parse_address (v : headValid d h)
theorem parse_byteIf {b c} (on : b = true → h.withPrefix d c = some h') (off : b = false → h' = h)
theorem parse_cons (c) : (Head.parse d (n + 1) h).feed (c :: bs) =
theorem parse_escape (m : h.map < 4) (s : startsOpcode (!d.is64Bit) .legacy h.map h.opcode.toNat) :
theorem parse_evex (t : Tidy h) (v : headValid d h) (e : h.encoding = .evex) (m : h.map ≠ 0)
theorem parse_headBytes (t : Tidy h) (v : headValid d h)
theorem parse_le {m} (le : n ≤ m) (e : (Head.parse d n h).feed bs = some x) :
theorem parse_legacy (t : Tidy h) (v : headValid d h) (e : h.encoding = .legacy)
theorem parse_legacyPrefixes (e : (Head.parse d n (legacyOf h)).feed bs = some x) :
theorem parse_les {m : Byte} (t : Tidy h) (v : headValid d h) (short : d.is64Bit = false)
theorem parse_more (e : (Head.parse d n h).feed bs = some x) :
theorem parse_vectorByte {c m : Byte} (short : d.is64Bit = false)
theorem parse_vex (t : Tidy h) (v : headValid d h) (e : h.encoding = .vex) (m : h.map ≠ 0)
theorem pp_byte {n p} (e : n % 4 = ppBits p) : MandatoryPrefix.ofBits ((byte n).slice 0 2) = p := by
theorem pp_lt (p) : ppBits p < 4 := by cases p <;> decide
theorem rex2_byte (m) (_ : m < 2) (a) (_ : a < 2) (b) (_ : b < 2) (c) (_ : c < 2) (w)
theorem slice_byte {n lo len} {x : Bits len} (e : n % 256 / 2 ^ lo % 2 ^ len = x.toNat) :
theorem with3E : Head.empty.withPrefix d 0x3E#8 = some { Head.empty with
theorem withSeg {s} (ds : s ≠ .ds) (v : (d.is64Bit && !d.allSegments) = true → s = .fs ∨ s = .gs) :
variable {d : Dialect} {h h' : Head} {n : Nat} {bs : List Byte} {x : Head × List Byte}
