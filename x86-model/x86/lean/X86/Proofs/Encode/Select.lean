




























      (run modrm s bs).map fun x => ((test x.1.2.dialect x.1.2.head x.1.1 c, x.1.2), x.2)
      (v.conditions.any (never vex facts) || oneSize && twoSizes v.conditions) then later
      modrm, hm, hb, run_parse, Parser.feed_byte, Parser.feed_byte_nil, changeHead, run_change,
      run_ite, lengthOf] <;> split <;> simp [*]
      run_long, operand64, isRegister, DecodeM.lengthCode, hasEmbeddedRounding, has, amd, wAllows,
    (e : excludes vex a b) : ¬(test d h m a ∧ test d h m b) := by
    (l.variants.filter (·.encoding == e)).map fun v => (v, l.read)
    (rowsAt (key / 16) opcodeRows).filter (spans key) = lines.filter (spans key) :=
    (rowsAt n rows).filter p = (rows.flatMap (·.2)).filter p
    (try cases ‹WBit›) <;>
    (∀ r ∈ rows, ∀ l ∈ r.2, p l = true → r.1 = n) →
    candidates h (linesByByte.getD h.opcode.toNat []) = linesAt h.opcodeKey h.encoding := by
    cases e : Nat.beq r.1 n
    else if !leads v.conditions facts &&
    else if shape == .fixed && !reads then none
    else if v.conditions.all (surely facts) then some [(v.tuple, read)]
    else later.map ((v.tuple, read) :: ·)
    else some ((test s.dialect s.head 0#8 c, s), bs) := by
    if readsModrm s.head.evexB c then
    if shape == .bare && reads then none
    let later := possible facts vex oneSize shape rest
    let reads := v.conditions.any (readsModrm false)
    List (Variant × DecodeM Instr) → Option (List (TupleType × DecodeM Instr))
    List.append_nil]
    List.getElem?_range this, Option.map_some, Option.getD_some, List.filter_filter]
    map5Lines, map6Lines, opcodeRows, List.flatMap_cons, List.flatMap_nil, List.append_assoc,
    Nat.ble (16 * r.1) l.first && Nat.ble (l.first + l.count) (16 * r.1 + 16) := by decide +kernel
    r.1 = key / 16 ∧ l.first / 16 = key / 16 := by
    rw [List.flatMap_cons, List.filter_append, ← filter_rowsAt rows fun x m => h x (.tail _ m)]
    show List.filter p (_root_.cond (Nat.beq r.1 n) _ _) = _
    simp [When.holds, WBit.holds, readsModrm, test, run_bind, run_pure, run_head, run_dialect,
    simp_all [Head.mandatory]
    split at e <;> simp_all [MandatoryPrefix.rep]
    · exact List.filter_append ..
    · rw [List.filter_eq_nil_iff.2 fun l m k => Nat.ne_of_beq_eq_false e (h r (.head _) l m k)]; rfl
   (0x040, row040x), (0x041, row041x), (0x042, row042x), (0x043, row043x), (0x044, row044x),
   (0x046, row046x), (0x048, row048x), (0x04A, row04Ax), (0x04C, row04Cx), (0x04D, row04Dx),
   (0x04F, row04Fx), (0x051, row051x), (0x052, row052x), (0x055, row055x), (0x056, row056x),
   (0x057, row057x), (0x05F, row05Fx), (0x061, row061x), (0x062, row062x), (0x064, row064x),
   (0x065, row065x), (0x068, row068x), (0x069, row069x), (0x06A, row06Ax), (0x06B, row06Bx),
   (0x06D, row06Dx), (0x07F, map7Lines)]
   (0x0F0, row0F0x), (0x0F1, row0F1x), (0x0F2, row0F2x), (0x0F3, row0F3x), (0x0F4, row0F4x),
   (0x0F383, row0F383x), (0x0F384, row0F384x), (0x0F385, row0F385x), (0x0F386, row0F386x),
   (0x0F387, row0F387x), (0x0F388, row0F388x), (0x0F389, row0F389x), (0x0F38A, row0F38Ax),
   (0x0F38B, row0F38Bx), (0x0F38C, row0F38Cx), (0x0F38D, row0F38Dx), (0x0F38E, row0F38Ex),
   (0x0F38F, row0F38Fx), (0x0F3A0, row0F3A0x), (0x0F3A1, row0F3A1x), (0x0F3A2, row0F3A2x),
   (0x0F3A3, row0F3A3x), (0x0F3A4, row0F3A4x), (0x0F3A5, row0F3A5x), (0x0F3A6, row0F3A6x),
   (0x0F3A7, row0F3A7x), (0x0F3AC, row0F3ACx), (0x0F3AD, row0F3ADx), (0x0F3AF, row0F3AFx),
   (0x0F5, row0F5x), (0x0F6, row0F6x), (0x0F7, row0F7x), (0x0F8, row0F8x), (0x0F9, row0F9x),
   (0x0FA, row0FAx), (0x0FB, row0FBx), (0x0FC, row0FCx), (0x0FD, row0FDx), (0x0FE, row0FEx),
   (0x0FF, row0FFx), (0x0F380, row0F380x), (0x0F381, row0F381x), (0x0F382, row0F382x),
   (0x6, row6x), (0x7, row7x), (0x8, row8x), (0x9, row9x), (0xA, rowAx), (0xB, rowBx),
   (0xC, rowCx), (0xD, rowDx), (0xE, rowEx), (0xF, rowFx), (0xD, rowD8), (0xD, rowD9),
   (0xD, rowDA), (0xD, rowDB), (0xD, rowDC), (0xD, rowDD), (0xD, rowDE), (0xD, rowDF),
  ((rowsAt (key / 16) opcodeRows).filter (spans key)).flatMap fun l =>
  [(0x0, row0x), (0x1, row1x), (0x2, row2x), (0x3, row3x), (0x4, row4x), (0x5, row5x),
  cases hm : h.modrm <;> cases bs <;> cases hb : h.evexB <;> cases c <;>
  cases x <;> simp_all [readsModrm, test, lengthOf]
  deriving DecidableEq
  facts.any fun x => if x.2 then excludes vex x.1 c || excludes vex c x.1 else x.1 == c
  have := h.opcode.isLt
  have := List.all_eq_true.1 (List.all_eq_true.1 in_rows r m) l k
  have := row_of (key := h.opcodeKey) a b
  have k : h.opcodeKey % 256 = h.opcode.toNat := by simp only [Head.opcodeKey, Bits.toNat]; omega
  lines_eq ▸ filter_rowsAt _ fun _ m _ k s => (row_of m k s).1
  obtain ⟨d, h, t, a, u⟩ := s
  obtain ⟨r, a, b⟩ := List.mem_flatMap.1 (lines_eq ▸ m)
  refine congrArg _ (List.filter_congr fun l m => ?_)
  rows.foldr (fun r rest => _root_.cond (Nat.beq r.1 n) (r.2 ++ rest) rest) []
  rw [Bool.eq_iff_iff]; simp [spans, Nat.blt_eq, Bits.toNat] at *; omega
  simp [spans, Nat.blt_eq] at *; omega
  simp only [candidates, linesAt, linesByByte, List.getD, List.getElem?_map, rowsAt_eq,
  simp only [lines, oneByteLines, x87EscapeLines, map0FLines, map0F38Lines, map0F3ALines, map4Lines,
  split at e <;> simp_all [test, wAllows, field_eq, Bits.toNat]
  unfold excludes at e
  | (v, read) :: rest =>
  | .amd => d.cpu.hasQuirk .amdEncodings
  | .apx => d.apx
  | .avx10Aux => 2 ≤ᵇ d.cpu.avx10Version || (d.cpu.has .avx10 && d.cpu.has .avx10Aux)
  | .avx10v2 => 2 ≤ᵇ d.cpu.avx10Version
  | .digit _ | .modrm _ | .register | .memory => true
  | .digit n => m.field 3 3 == n
  | .digit n, .digit k | .modrm n, .modrm k => n != k
  | .has feature => d.cpu.has feature
  | .hasUnless512 feature => lengthOf h m == 2 || d.cpu.has feature
  | .intel => !d.cpu.hasQuirk .amdEncodings
  | .lengthIn _ | .hasUnless512 _ => evexB
  | .lengthIn a, .lengthIn b => (a.map Length.code).all (!(b.map Length.code).contains ·)
  | .lengthIn lengths => (lengths.map Length.code).contains (lengthOf h m)
  | .locked => h.lock
  | .mandatory p => h.mandatory == p
  | .mandatory p, .mandatory q => p != q
  | .mandatory p, .noRep => !vex && p.rep != .none
  | .memory => !(m.field 6 2 == 3)
  | .modrm n => m.toNat == n
  | .modrm n, .digit k => n / 8 % 8 != k
  | .modrm n, .memory => n / 64 % 4 == 3
  | .noRep => h.rep == .none
  | .noRex2 => !h.rex2
  | .not64 => !d.is64Bit
  | .only64 => d.is64Bit
  | .register => m.field 6 2 == 3
  | .register, .memory | .only64, .not64 | .amd, .intel | .rex2, .noRex2 => true
  | .rex2 => h.rex2
  | .rexB => h.b != 0
  | .w .w0, .w .w1 | .w .w0, .w .size64 | .w .size32, .w .size64 | .w .size64, .not64 => true
  | .w bit => wAllows d h.w bit
  | [] => none
  | [], _ => rfl
  | _ => false
  | _, _ => false
  | c :: cs, x :: facts => c == x.1 && leads cs facts
  | cs, _ => cs.isEmpty
  | r :: rows, h => by
  · exact fun x a b y c k => e x a y c (k.trans b.symm)
  · rintro (a | a) b <;> simp_all
  · rintro rfl r
-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-! Which lines can fit a form, found by comparing conditions. -/
/-- `When.holds`, once ModRM is known. -/
/-- How a form uses ModRM: not at all, as part of the opcode, or for an operand. -/
/-- The facts start with these conditions. A quick test for the line that is meant. -/
/-- The lines by rows of 16 opcodes, so that evaluation looks at few of them. -/
/-- The lines that may fit, up to the first that surely does. -/
@[expose] public section
abbrev Facts := List (When × Bool)
def excludes (vex : Bool) : When → When → Bool
def leads : List When → Facts → Bool
def lengthOf (h : Head) (m : Byte) : Nat := if h.evexB && m.field 6 2 == 3 then 2 else h.ll.toNat
def linesAt (key : Nat) (e : Encoding) : List (Variant × DecodeM Instr) :=
def never (vex : Bool) (facts : Facts) (c : When) : Bool :=
def opcodeRows : List (Nat × List Line) :=
def possible (facts : Facts) (vex oneSize : Bool) (shape : Shape) :
def readsModrm (evexB : Bool) : When → Bool
def rowsAt (n : Nat) (rows : List (Nat × List Line)) : List Line :=
def spans (key : Nat) (l : Line) : Bool := Nat.ble l.first key && Nat.blt key (l.first + l.count)
def surely (facts : Facts) (c : When) : Bool := facts.contains (c, true)
def test (d : Dialect) (h : Head) (m : Byte) : When → Bool
def twoSizes (cs : List When) : Bool := cs.contains (.mandatory .p66) && cs.contains (.w .size64)
end X86.Encode
inductive Shape | bare | fixed | operand
module
namespace X86.Encode
open Insn Decode DecodeM
public import X86.Proofs.Encode.Address
theorem candidates_eq (h : Head) :
theorem filter_rowsAt {n p} : (rows : List (Nat × List Line)) →
theorem in_rows : opcodeRows.all fun r => r.2.all fun l =>
theorem leb_false {a b : Nat} : (a ≤ᵇ b) = false ↔ b < a := by simp [← Bool.not_eq_true]
theorem lines_eq : lines = opcodeRows.flatMap (·.2) := by
theorem row_of {key r l} (m : r ∈ opcodeRows) (k : l ∈ r.2) (s : spans key l) :
theorem rowsAt_eq (key) :
theorem run_holds (c : When) : run c.holds s bs =
theorem test_excludes {d h m a b vex} (pp : vex = false → h.rep = .none → h.pp.rep = .none)
theorem test_free {d h m x} (e : readsModrm h.evexB x = false) : test d h 0#8 x = test d h m x := by
variable {s : DecodeState} {bs : List Byte}
