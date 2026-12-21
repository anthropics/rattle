-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
module

public import X86.Proofs.Encode.Address

/-! Which lines can fit a form, found by comparing conditions. -/

@[expose] public section
namespace X86.Encode
open Insn Decode DecodeM

def lengthOf (h : Head) (m : Byte) : Nat := if h.evexB && m.field 6 2 == 3 then 2 else h.ll.toNat

/-- `When.holds`, once ModRM is known. -/
def test (d : Dialect) (h : Head) (m : Byte) : When → Bool
  | .mandatory p => h.mandatory == p
  | .noRep => h.rep == .none
  | .w bit => wAllows d h.w bit
  | .rexB => h.b != 0
  | .locked => h.lock
  | .rex2 => h.rex2
  | .noRex2 => !h.rex2
  | .apx => d.apx
  | .digit n => m.field 3 3 == n
  | .modrm n => m.toNat == n
  | .register => m.field 6 2 == 3
  | .memory => !(m.field 6 2 == 3)
  | .only64 => d.is64Bit
  | .not64 => !d.is64Bit
  | .lengthIn lengths => (lengths.map Length.code).contains (lengthOf h m)
  | .has feature => d.cpu.has feature
  | .hasUnless512 feature => lengthOf h m == 2 || d.cpu.has feature
  | .avx10v2 => 2 ≤ᵇ d.cpu.avx10Version
  | .avx10Aux => 2 ≤ᵇ d.cpu.avx10Version || (d.cpu.has .avx10 && d.cpu.has .avx10Aux)
  | .amd => d.cpu.hasQuirk .amdEncodings
  | .intel => !d.cpu.hasQuirk .amdEncodings

def readsModrm (evexB : Bool) : When → Bool
  | .digit _ | .modrm _ | .register | .memory => true
  | .lengthIn _ | .hasUnless512 _ => evexB
  | _ => false

variable {s : DecodeState} {bs : List Byte}

theorem run_holds (c : When) : run c.holds s bs =
    if readsModrm s.head.evexB c then
      (run modrm s bs).map fun x => ((test x.1.2.dialect x.1.2.head x.1.1 c, x.1.2), x.2)
    else some ((test s.dialect s.head 0#8 c, s), bs) := by
  obtain ⟨d, h, t, a, u⟩ := s
  cases hm : h.modrm <;> cases bs <;> cases hb : h.evexB <;> cases c <;>
    (try cases ‹WBit›) <;>
    simp [When.holds, WBit.holds, readsModrm, test, run_bind, run_pure, run_head, run_dialect,
      run_long, operand64, isRegister, DecodeM.lengthCode, hasEmbeddedRounding, has, amd, wAllows,
      modrm, hm, hb, run_parse, Parser.feed_byte, Parser.feed_byte_nil, changeHead, run_change,
      run_ite, lengthOf] <;> split <;> simp [*]

theorem test_free {d h m x} (e : readsModrm h.evexB x = false) : test d h 0#8 x = test d h m x := by
  cases x <;> simp_all [readsModrm, test, lengthOf]

theorem leb_false {a b : Nat} : (a ≤ᵇ b) = false ↔ b < a := by simp [← Bool.not_eq_true]

def excludes (vex : Bool) : When → When → Bool
  | .mandatory p, .mandatory q => p != q
  | .mandatory p, .noRep => !vex && p.rep != .none
  | .w .w0, .w .w1 | .w .w0, .w .size64 | .w .size32, .w .size64 | .w .size64, .not64 => true
  | .digit n, .digit k | .modrm n, .modrm k => n != k
  | .modrm n, .digit k => n / 8 % 8 != k
  | .modrm n, .memory => n / 64 % 4 == 3
  | .lengthIn a, .lengthIn b => (a.map Length.code).all (!(b.map Length.code).contains ·)
  | .register, .memory | .only64, .not64 | .amd, .intel | .rex2, .noRex2 => true
  | _, _ => false

theorem test_excludes {d h m a b vex} (pp : vex = false → h.rep = .none → h.pp.rep = .none)
    (e : excludes vex a b) : ¬(test d h m a ∧ test d h m b) := by
  unfold excludes at e
  split at e <;> simp_all [test, wAllows, field_eq, Bits.toNat]
  · rintro rfl r
    simp_all [Head.mandatory]
    split at e <;> simp_all [MandatoryPrefix.rep]
  · rintro (a | a) b <;> simp_all
  · exact fun x a b y c k => e x a y c (k.trans b.symm)

abbrev Facts := List (When × Bool)

def surely (facts : Facts) (c : When) : Bool := facts.contains (c, true)
def never (vex : Bool) (facts : Facts) (c : When) : Bool :=
  facts.any fun x => if x.2 then excludes vex x.1 c || excludes vex c x.1 else x.1 == c

/-- The facts start with these conditions. A quick test for the line that is meant. -/
def leads : List When → Facts → Bool
  | c :: cs, x :: facts => c == x.1 && leads cs facts
  | cs, _ => cs.isEmpty
