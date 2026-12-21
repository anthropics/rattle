-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
module

public import X86.Proofs.Encode.Complete

/-! From a selected line and its reader to the whole decoder. -/

@[expose] public section
namespace X86.Encode
open Insn Decode DecodeM
variable {α β : Type} {f : Form} {c : Ctx f} {p : Pos} {E : Slots}
attribute [local simp] Form.segmentFits Form.broadcastFits Form.roundingFits

def shapeOf (E : Slots) (v : Variant) : Shape :=
  if E.contains .operand then .operand else if (rmOf v).isSome then .fixed else .bare

/-- LES, LDS and BOUND. -/
def isFarLoad (E : Slots) (key : Nat) (v : Variant) : Bool :=
  [0xC4, 0xC5, 0x62].contains key && v.encoding == .legacy && v.conditions.contains .not64 &&
    E.contains .notReg

def noLength (E : Slots) (v : Variant) : Bool :=
  !E.contains .length && !E.contains .static && firstLength v == .v128

def scalarOpcodes (p : MandatoryPrefix) : List Nat :=
  if p.rep == .none then [0x2E, 0x2F] else
    [0x10, 0x11, 0x2A, 0x2C, 0x2D, 0x51, 0x58, 0x59, 0x5A, 0x5C, 0x5D, 0x5E, 0x5F, 0xC2]

def opcodeOk (E : Slots) (key : Nat) (v : Variant) : Bool :=
  let map := mapOf key
  let p := prefixIn v.conditions
  256 * [0, 0x0F, 0x0F38, 0x0F3A].getD map map + key % 256 == key && map <ᵇ 8 &&
    (v.encoding != .legacy || map <ᵇ 4) && (v.encoding != .vex || map != 4) &&
    (startsOpcode (v.conditions.contains .not64) v.encoding map (key % 256) || isFarLoad E key v) &&
    ![0x0FB9, 0x0FFF].contains key && (key != 0x0FAE || v.encoding == .legacy || p != .p66) &&
    (v.encoding != .vex || map != 1 || !(scalarOpcodes p).contains (key % 256) ||
      !E.contains .length && firstLength v == .v128)

def suits (E : Slots) (code low : Nat) (v : Variant) : Bool :=
  (!E.contains .modrm || shapeOf E v != .bare) && !(E.contains .immFirst && E.contains .operand) &&
    (!E.contains .rm || shapeOf E v != .fixed) &&
    (!E.contains .size || plainSize (mapOf (code + low)) v) && code % align E == 0 &&
    (!E.contains .rep || v.encoding == .legacy) && (!E.contains .noLength || noLength E v) &&
    (!E.contains .vsib || !E.contains .vvvv || v.encoding != .evex) &&
    (!E.contains .long || longOnly v)

def factIf (b : Bool) (c : When) (value : Bool) : Facts := if b then [(c, value)] else []

/-- What holds whatever the prefixes. -/
def plainFacts (E : Slots) (v : Variant) : Facts :=
  (v.conditions.filter (!isPrefix ·)).map (·, true) ++
    factIf (!E.contains .w && !v.conditions.any setsW) (.w .w0) true ++
    factIf (!E.contains .lock) .locked false ++ factIf (!E.contains .rm) .rexB false ++
    factIf (!E.contains .memory) .register true ++ factIf (E.contains .notReg) .memory true ++
    factIf (!E.contains .reg) (.digit (digitOf v % 8)) true

def factsOf (E : Slots) (v : Variant) : Facts :=
  v.conditions.map (·, true) ++ plainFacts E v ++
    factIf (!E.contains .rep && !E.contains .size) (.mandatory (prefixIn v.conditions)) true ++
    factIf (!E.contains .rep && (prefixIn v.conditions).rep == .none) .noRep true

def select (E : Slots) (extra : Nat → Facts) :
    Row → (low : Nat) → Option (List (TupleType × DecodeM Instr))
  | (code, v), low =>
    if opcodeOk E (code + low) v && suits E code low v then
      possible (factsOf E v ++ extra low) (v.encoding != .legacy && mapOf (code + low) != 4)
        (E.contains .size) (shapeOf E v) (linesAt (code + low) v.encoding)
    else none

def fill (x : α) (xs : Option (List α)) : Option (List α) := some ((xs.getD []).map fun _ => x)

/-- Every line that can fit has this reader. Proved by evaluation. -/
structure Selects (E : Slots) (extra : Nat → Facts) (read : DecodeM Instr) (rows : List Row) :
    Prop where
  eq : rows.map (fun r => (lows E).map (select E extra r)) =
    rows.map fun r => (lows E).map fun low => fill (r.2.tuple, read) (select E extra r low)

/-- Some AMD processors ignore EVEX.b or prefixes of `0F 01`. That reading cannot end early if it
is not tried, if ModRM is the last byte, or if no line fits. -/
def calm (E : Slots) (r : Row) : Bool :=
  (!E.contains .rounding || !E.contains .imm || r.2.encoding != .evex) &&
    (0x0F01 <ᵇ r.1 || r.1 + 15 <ᵇ 0x0F01 || !E.contains .low && r.2.encoding == .legacy &&
      (r.1 != 0x0F01 || !E.contains .memory && !E.contains .imm ||
        !E.contains .size && !E.contains .rep && (prefixIn r.2.conditions == .np ||
          E.contains .operand && (linesAt 0x0F01 .legacy).all fun x =>
            x.1.conditions.any (never false ((.mandatory .np, true) :: plainFacts E r.2)))))

def aboutLength : When → Bool
  | .lengthIn _ | .hasUnless512 _ => true
  | _ => false

/-- Whatever the length, no other line fits. -/
def alone (r : Row) : Bool :=
  (linesAt r.1 r.2.encoding).all fun x => x.1.conditions == r.2.conditions ||
    x.1.conditions.any (never true ((r.2.conditions.filter (!aboutLength ·)).map (·, true)))

/-- Such a processor reads the relaxed form, or finds no line. -/
def relaxes (E : Slots) (r : Row) : Bool :=
  if r.1 == 0x0F01 then
    !E.contains .low && !E.contains .rounding && !E.contains .rep && !E.contains .split &&
      r.2.encoding == .legacy && !r.2.conditions.any isPrefix && !E.contains .length
  else (0x0F01 <ᵇ r.1 || r.1 + 15 <ᵇ 0x0F01) && !E.contains .size && !E.contains .static &&
    !E.contains .low && firstLength r.2 == .v128 && alone r

/-! The form and its bytes -/

theorem Ctx.rounds (c : Ctx f) (e : f.operands.rounding.isSome) : f.rm.isRegister := by
  have := c.valid
  cases k : f.operands.rounding <;> simp_all [Form.valid]

theorem Ctx.broadcasts (c : Ctx f) (e : f.operands.broadcast) : f.rm.isMemory := by
  have := c.valid
  simp_all [Form.valid]

theorem notMemory {x : RmField} (e : x.isRegister) : x.isMemory = false := by
  cases x <;> first | rfl | cases e

theorem Ctx.evexB (c : Ctx f) (e : c.h.evexB) : f.rm.bare = false := by
  rcases Bool.or_eq_true_iff.1 e with e | e
  · simp [RmField.bare, c.broadcasts e]
  · simp [RmField.bare, c.rounds e]

theorem Ctx.length (c : Ctx f) : lengthOf c.h c.m = f.shownLength.code := by
  unfold lengthOf Form.shownLength
  cases k : f.operands.rounding
  · have : c.h.ll.toNat = f.length.code := by
      simp only [Form.head, Form.lengthBits, k]; cases f.length <;> rfl
    cases b : f.operands.broadcast
    · simp [this]; simp [Form.head, b, k]
    · simp [this, c.notReg (c.broadcasts b)]
  · simp [c.notMem (notMemory (c.rounds (by simp [k]))), Form.head, k]

theorem meets_test {x} (e : f.meets c.d x) : test c.d c.h c.m x := by
  have := c.digit
  have := c.m.isLt
  cases x <;> simp only [test, c.length] <;> try exact e
  all_goals simp only [Form.meets] at e
  · rwa [c.digit]
  · have := c.notMem (by simp_all)
    simp_all [field_eq, Bits.toNat]; omega
  · simp [c.notMem (by simpa using e)]
  · simp [c.notReg e]
  · simpa using ⟨_, by simpa using e, rfl⟩
  · cases h : f.shownLength <;> simp_all

theorem tidy_head {d} (ok : opcodeOk E f.opcodeKey f.variant) : Tidy (f.head d) := by
  simp [opcodeOk] at ok
  obtain ⟨⟨⟨⟨⟨⟨⟨-, _⟩, _⟩, _⟩, -⟩, -⟩, -⟩, -⟩ := ok
  constructor <;> simp [Form.head, upper, bit3, bit4, leb_false] <;> grind (splits := 20)

theorem key_head {d} (ok : opcodeOk E f.opcodeKey f.variant) :
    (f.head d).opcodeKey = f.opcodeKey := by
  simp only [opcodeOk, Bool.and_eq_true] at ok
  simpa [Form.head, Head.opcodeKey, byte] using ok.1.1.1.1.1.1.1

theorem context {n d ops} (v : f.valid d) (e : f.operandBytes n d = some ops)
    (r : f.operands.recorded.all (· == (f.head d).opcode.zext 3 ++ ops.headD 0#8)) :
    ∃ c : Ctx f, c.d = d ∧ ∀ xs, c.bytes ⟨.start, [], xs⟩ = ops ++ xs := by
  have hold : ∀ rb : RmBytes, Holds (byte (64 * rb.modBits + 8 * (f.reg.number % 8) + rb.rm)) rb :=
    fun _ _ _ => by simp only [field_byte]; omega
  have rec' : ∀ rb, ops = modrmBytes f.reg.number rb → ∀ x, f.operands.recorded = some x →
      (f.head d).opcode.zext 3 ++ byte (64 * rb.modBits + 8 * (f.reg.number % 8) + rb.rm) = x := by
    rintro _ rfl x k; rw [k] at r; exact (eq_of_beq r).symm
  unfold Form.operandBytes at e
  split at e <;> rename_i h
  iterate 2
   ·cases e
    refine ⟨⟨d, byte (64 * 3 + 8 * (f.reg.number % 8) + f.rm.register.number % 8), [], none, v, ?_,
      fun b => ?_, fun _ => ⟨?_, ?_, rfl, rfl⟩, by simp [h, RmField.isMemory], by simp [h],
      by simp [h]⟩, rfl, fun xs => by simp only [Ctx.bytes, h]; rfl⟩
    rotate_left
    · first | (rw [h] at b; cases b; done) | (rw [h]; exact rec' ⟨3, _, []⟩ rfl)
    all_goals rw [field_byte]; omega
  all_goals
    replace e := Option.map_eq_some_iff.1 e
    obtain ⟨rb, e, rfl⟩ := e
  · obtain ⟨a, b, sb, A, o, ba, dp, k⟩ := address_sound (h := { f.head d with modrm := some _ }) rfl
      (hold rb) e (by rw [← h]; rfl) (by rw [← h]; rfl) (by rw [← h]; rfl)
    have := hold rb (by omega) a
    refine ⟨⟨d, _, rb.rest, some A, v, by rw [field_byte]; omega, fun _ => rec' rb rfl,
      by simp [h, RmField.isMemory], fun _ => by omega, fun _ _ _ e' => ?_, by simp [h]⟩, rfl,
      fun xs => by simp only [Ctx.bytes, h]; rfl⟩
    cases h.symm.trans e'
    exact ⟨fun s t => this.2.trans (sb s (by simp [Form.writing, t])), A, rfl, o, ba, dp,
      fun _ _ _ => k _ _ _ _ rfl⟩
  · rename_i ba ix sc dp
    obtain ⟨a, b, k⟩ :=
      vsib_sound (d := d) (size := .b32) (h := { f.head d with modrm := some _ }) rfl
      (hold rb) nofun e (by rw [← h]; rfl)
      (by simp only [Form.head, h, RmField.indexNumber, bit3]; omega)
    have := hold rb (by omega) (by omega)
    refine ⟨⟨d, _, rb.rest, some ⟨false, ba, some (ix % 16), sc, dp⟩, v,
      by rw [field_byte]; omega, fun _ => rec' rb rfl,
      by simp [h, RmField.isMemory], fun _ => by omega, by simp [h], fun _ _ _ _ e' => ?_⟩, rfl,
      fun xs => by simp only [Ctx.bytes, h]; rfl⟩
    cases h.symm.trans e'
    exact ⟨by omega, rfl, fun _ _ _ => k _ _ _ _ rfl⟩

/-! Selection -/

theorem allHold_run {t xs} : (cs : List When) → ∀ ph,
    (f.rm.bare = true → cs.any (readsModrm false) = false) →
    ∃ ph', run (allHold cs) (c.stateWith t ⟨ph, [], xs⟩) (c.bytes ⟨ph, [], xs⟩) =
      some ((cs.all (test c.d c.h c.m), c.stateWith t ⟨ph', [], xs⟩), c.bytes ⟨ph', [], xs⟩) ∧
      (ph ≠ .start ∨ cs.all (test c.d c.h c.m) ∧ cs.any (readsModrm false) → ph' ≠ .start)
  | [], ph, _ => ⟨ph, run_pure _, by simp⟩
  | x :: cs, ph, e => by
    have : ∃ ph', run x.holds (c.stateWith t ⟨ph, [], xs⟩) (c.bytes ⟨ph, [], xs⟩) =
        some ((test c.d c.h c.m x, c.stateWith t ⟨ph', [], xs⟩), c.bytes ⟨ph', [], xs⟩) ∧
        (ph ≠ .start ∨ readsModrm false x → ph' ≠ .start) := by
      rw [run_holds]
      split <;> rename_i r
      · have : f.rm.bare = false := by
          cases b : c.h.evexB
          · cases h : f.rm.bare <;> simp_all [Ctx.stateWith]
          · exact c.evexB b
        exact ⟨_, by rw [modrm_any this]; cases x <;> rfl, fun _ => by cases ph <;> nofun⟩
      · exact ⟨ph, by rw [test_free (m := c.m) (by simpa using r)]; cases x <;> rfl,
          by cases x <;> simp_all [readsModrm]⟩
    obtain ⟨ph', h, k⟩ := this
    simp only [allHold, run_bind, h, Option.bind_some, List.all_cons]
    cases test c.d c.h c.m x
    · exact ⟨_, run_pure _, by simp_all⟩
    · obtain ⟨q, a, b⟩ := allHold_run cs ph' (by simp_all)
      exact ⟨q, a, by simp only [List.any_cons]; grind⟩

theorem refuted {d h m facts vex} {cs : List When} (hf : ∀ x ∈ facts, test d h m x.1 = x.2)
    (pp : vex = false → h.rep = .none → h.pp.rep = .none) (e : cs.any (never vex facts)) :
    cs.all (test d h m) = false := by
  simp only [List.all_eq_false, List.any_eq_true, never] at *
  obtain ⟨x, a, ⟨y, b⟩, m, k⟩ := e
  refine ⟨x, a, fun _ => ?_⟩
  have := hf _ m
  cases b <;> simp at k
  · simp_all
  · rcases k with k | k <;> exact absurd ⟨‹_›, ‹_›⟩ (test_excludes pp k)

/-- The reader takes all the bytes and uses all the fields. -/
def Ends' (c : Ctx f) (read : DecodeM Instr) (P : Instr → Prop) (p : Pos) : Prop :=
  ∃ i q, P i ∧ Reads c read p i q ∧ c.bytes q = [] ∧ (c.state q).unused = []

theorem firstFit_run {facts vex one shape read P xs} (hf : ∀ x ∈ facts, test c.d c.h c.m x.1 = x.2)
    (pp : vex = false → c.h.rep = .none → c.h.pp.rep = .none)
    (two : one = true → ∀ cs, twoSizes cs → cs.all (test c.d c.h c.m) = false)
    (bare : f.rm.bare → shape = .bare)
    (rd : ∀ ph, (shape = .fixed → ph ≠ .start) → Ends' c read P ⟨ph, [], xs⟩) (cands) : ∀ {ys ph},
    possible facts vex one shape cands = some ys → (∀ y ∈ ys, y = (f.variant.tuple, read)) →
    ∃ i q, P i ∧ run (firstFit cands) (c.stateWith .unscaled ⟨ph, [], xs⟩) (c.bytes ⟨ph, [], xs⟩) =
      some ((i, c.state q), []) := by
  induction cands with
  | nil => intro _ _ e; cases e
  | cons x rest ih =>
    intro ys ph e all
    obtain ⟨v, r⟩ := x
    simp only [possible] at e
    split at e; · cases e
    obtain ⟨ph', h, seen⟩ := allHold_run (c := c) (t := .unscaled) (xs := xs) v.conditions ph
      (fun b => by simp_all)
    simp only [firstFit, run_bind, h, Option.bind_some]
    split at e
    · have : v.conditions.all (test c.d c.h c.m) = false := by
        rename_i k
        rcases Bool.or_eq_true_iff.1 (Bool.and_eq_true_iff.1 k).2 with k | k
        · exact refuted hf pp k
        · exact two (Bool.and_eq_true_iff.1 k).1 _ (Bool.and_eq_true_iff.1 k).2
      rw [this]; exact ih e all
    split at e; · cases e
    cases ok : v.conditions.all (test c.d c.h c.m)
    · split at e
      · simp only [List.all_eq_true, List.all_eq_false, surely, List.contains_iff_mem] at *
        rename_i k
        obtain ⟨x, a, b⟩ := ok
        exact absurd (hf _ (k x a)) b
      · obtain ⟨zs, e', rfl⟩ := Option.map_eq_some_iff.1 e
        exact ih e' fun y hy => all y (.tail _ hy)
    · have : (v.tuple, r) ∈ ys := by
        split at e; · cases e; simp
        obtain ⟨zs, e, rfl⟩ := Option.map_eq_some_iff.1 e
        simp
      obtain ⟨t, rfl⟩ := Prod.mk.inj (all _ this)
      obtain ⟨i, q, a, x, dn⟩ := rd ph' fun s => seen (.inr ⟨ok, by simp_all⟩)
      refine ⟨i, q, a, ?_⟩
      simp only [run_bind, run_change, Option.bind_some, t]
      erw [show run r _ _ = _ from x]
      simp [allUsed, run_bind, run_state, dn, run_require, run_pure]

theorem Ctx.marked (c : Ctx f) (l : Only E f.operands) : marked E f.operands := by
  refine (Bool.or_eq_true_iff.1 l.marked).resolve_left fun n => ?_
  obtain ⟨x, m, n⟩ := List.any_eq_true.1 n
  have : f.grants c.d x := by have := c.valid; simp_all [Form.valid]
  cases x <;> first | cases n; done | cases this

/-- What the shape says of the operand. -/
theorem Ctx.shape (c : Ctx f) (l : Only E f.operands)
    (s : E.contains .rm → shapeOf E f.variant ≠ .fixed) :
    (f.rm.bare = true ↔ shapeOf E f.variant = .bare) ∧
    (E.contains .rm = false → f.rm.baseNumber < 8) ∧
    (shapeOf E f.variant = .fixed → f.rm.isMemory = false ∧ f.rm.indexNumber = 0) ∧
    (E.contains .memory = false → f.rm.isMemory = false) ∧ (E.contains .notReg → f.rm.isMemory) ∧
    f.rm.vectorIndex.isSome = f.operands.rm.any (·.vectorIndex.isSome) := by
  have m := c.marked l
  have n := l.clear (s := .rm) (·.rm) none rfl
  have r := @rmOf_eq f.variant
  have : f.rm = (f.operands.rm.or (rmOf f.variant)).getD (.inOpcode (.plain 0)) := rfl
  simp only [Encode.marked, Bool.and_eq_true, shapeOf, this] at *
  cases a : f.operands.rm <;> cases b : rmOf f.variant <;>
    (try obtain ⟨_, _, rfl⟩ := r b) <;> cases k : E.contains .operand <;>
    simp_all [RmField.bare, RmField.isMemory, RmField.isRegister, RmField.baseNumber,
      RmField.indexNumber, RegField.number, RmField.vectorIndex] <;> grind

theorem plainFacts_hold (l : Only E f.operands)
    (s : E.contains .rm → shapeOf E f.variant ≠ .fixed) :
    ∀ x ∈ plainFacts E f.variant, isPrefix x.1 = false ∧ test c.d c.h c.m x.1 = x.2 := by
  have mt : ∀ x ∈ f.variant.conditions, f.meets c.d x := by have := c.valid; simp_all [Form.valid]
  obtain ⟨-, a, -, b, e, -⟩ := c.shape l s
  simp only [plainFacts, factIf, List.mem_append, List.mem_map, List.mem_filter,
    List.mem_ite_nil_right, List.mem_singleton, Bool.not_eq_true', Bool.and_eq_true]
  rintro _ ((((((⟨y, hy, rfl⟩ | ⟨k, rfl⟩) | ⟨k, rfl⟩) | ⟨k, rfl⟩) | ⟨k, rfl⟩) |
    ⟨k, rfl⟩) | ⟨k, rfl⟩)
  · exact ⟨hy.2, meets_test (mt y hy.1)⟩
  · simp [isPrefix, test, wAllows, Form.head, k.2, l.clear (·.w) false rfl k.1]
  · exact ⟨rfl, l.clear (·.lock) false rfl k⟩
  · have := a k
    simp [isPrefix, test, Form.head, upper, bit3, bit4]; omega
  · exact ⟨rfl, meets_test (by simp [Form.meets, b k])⟩
  · exact ⟨rfl, meets_test (e k)⟩
  · exact ⟨rfl, meets_test (by simp [Form.meets, Form.reg, digitOf, l.clear (·.reg) none rfl k])⟩

theorem facts_hold (l : Only E f.operands) (s : E.contains .rm → shapeOf E f.variant ≠ .fixed) :
    ∀ x ∈ factsOf E f.variant, test c.d c.h c.m x.1 = x.2 := by
  have mt : ∀ x ∈ f.variant.conditions, f.meets c.d x := by have := c.valid; simp_all [Form.valid]
  simp only [factsOf, factIf, List.mem_append, List.mem_map, List.mem_ite_nil_right,
    List.mem_singleton, Bool.not_eq_true', Bool.and_eq_true]
  rintro _ (((⟨y, hy, rfl⟩ | k) | ⟨k, rfl⟩) | ⟨k, rfl⟩)
  · exact meets_test (mt y hy)
  · exact (plainFacts_hold l s _ k).2
  · simp only [test, Head.mandatory, Form.head, l.clear (·.rep) none rfl k.1,
      l.clear (·.size) none rfl k.2]
    cases prefixIn _ <;> cases f.variant.encoding == .legacy <;>
      cases mapOf f.opcodeKey == 4 <;> rfl
  · have := k.2
    simp only [test, Form.head, l.clear (·.rep) none rfl k.1]
    grind [MandatoryPrefix.rep]

theorem Ctx.settle (c : Ctx f) {ph xs t} (e : f.rm.isMemory = false ∧ f.rm.indexNumber = 0)
    (s : ph ≠ .start) : c.stateWith t ⟨ph, [], xs⟩ = c.stateWith t ⟨.address, [], xs⟩ ∧
      c.bytes ⟨ph, [], xs⟩ = c.bytes ⟨.address, [], xs⟩ := by
  obtain ⟨-, -, r, n⟩ := c.notMem e.1
  cases ph; · exact absurd rfl s
  · refine ⟨?_, by simp [Ctx.bytes, r]; rfl⟩
    have : .x4 ∉ c.h.setFields := by simp [Head.setFields, Form.head, e.2, bit4]
    simp only [Ctx.stateWith, n]
    congr 1
    refine List.filter_congr fun x hx => ?_
    have : (x == .x4) = false := by simpa using fun (h : x = .x4) => this (h ▸ hx)
    simp [Pos.uses, this]
  · exact ⟨rfl, rfl⟩

theorem Ctx.spent (c : Ctx f) {q} (r : Ready f q) (u : ∀ g, setBy f.operands g → q.uses g)
    (v : f.rm.vectorIndex.isSome = f.operands.rm.any (·.vectorIndex.isSome)) :
    (c.state q).unused = [] := by
  have x4 : q.uses .x4 = true ∨ f.rm.indexNumber = 0 := by
    cases h : f.rm <;> simp_all [Ready, Pos.uses, RmField.bare, RmField.indexNumber,
      RmField.isRegister, RmField.isMemory]
  have vv : (f.operands.vvvv = none → f.vvvv.number % 16 = 0) ∧
      (f.operands.vvvv = none → f.rm.vectorIndex = none → f.vvvv.number = 0) := by
    unfold Form.vvvv
    cases f.rm <;> simp +contextual [RmField.vectorIndex, RegField.number]
  simp only [Ctx.stateWith, List.filter_eq_nil_iff]
  intro g
  have := u g
  cases g <;> simp [Head.setFields, Form.head, bit4, setBy, ← v] at * <;>
    grind [Option.isSome_iff_ne_none]

theorem byLine_run {extra read P ph} (l : Only E f.operands) (h : Finds E read P f.operands)
    (sel : select E extra (f.opcode, f.variant) f.operands.low =
      fill (f.variant.tuple, read) (select E extra (f.opcode, f.variant) f.operands.low))
    (ex : ∀ x ∈ extra f.operands.low, test c.d c.h c.m x.1 = x.2) :
    opcodeOk E f.opcodeKey f.variant ∧ suits E f.opcode f.operands.low f.variant ∧
    ∃ i q, P i ∧ run byLine (c.stateWith .unscaled ⟨ph, [], f.operands.imm⟩)
      (c.bytes ⟨ph, [], f.operands.imm⟩) = some ((i, c.state q), []) := by
  simp only [select] at sel
  split at sel; rotate_left; · cases sel
  rename_i ok
  obtain ⟨ok, su⟩ := Bool.and_eq_true_iff.1 ok
  refine ⟨ok, su, ?_⟩
  simp only [suits, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', bne_iff_ne, beq_iff_eq,
    noLength] at su
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨s1, s2⟩, s3⟩, s4⟩, s5⟩, s6⟩, s7⟩, s8⟩, s9⟩ := su
  have s3 : E.contains .rm → _ := fun e => s3.resolve_left (by simp only [e]; nofun)
  obtain ⟨b1, -, b3, -, -, b6⟩ := c.shape l s3
  have mk := c.marked l
  have car : Carries c E f.operands := by
    refine ⟨rfl, by have := c.valid; simp_all [Form.valid], by grind, fun e => ?_, s5, by grind,
      fun e => ?_, fun e => ?_, fun e => s9.resolve_left (by simp only [e]; nofun),
      fun _ => form_base⟩
    · exact s4.resolve_left (by simp only [e]; nofun)
    · obtain ⟨⟨a, b⟩, k⟩ := s7.resolve_left (by simp only [e]; nofun)
      have : f.length = .v128 := by
        simpa [Form.length, firstLength, l.clear (·.length) none rfl a] using k
      unfold Form.lengthBits
      split
      · simp_all [Encode.marked, isStatic]
      · rfl
      · rw [this]
    · rcases s8 with (k | k) | k
      · cases e.symm.trans k
      · exact .inl (l.clear (·.vvvv) none rfl k)
      · exact .inr k
  have := firstFit_run (c := c) (ph := ph) (P := P) (xs := f.operands.imm)
    (List.forall_mem_append.2 ⟨facts_hold l s3, ex⟩)
    (by simp [Form.head, Form.opcodeKey]; grind [MandatoryPrefix.rep]) (fun e cs k => ?_) b1.1
    (fun ph fx => ?_) _ sel (fun y hy => let ⟨_, _, e⟩ := List.mem_map.1 hy; e.symm)
  · rwa [← Form.opcodeKey, ← key_head (d := c.d) ok,
      show f.variant.encoding = c.h.encoding from rfl,
      ← candidates_eq] at this
  · have := car.size e
    simp only [twoSizes, Bool.and_eq_true, List.contains_iff_mem, plainSize, Encode.marked] at *
    refine Bool.eq_false_iff.2 fun a => ?_
    have x := List.all_eq_true.1 a _ k.1
    have y := List.all_eq_true.1 a _ k.2
    have z := mk.2
    simp only [test, wAllows, Head.mandatory, Form.head] at x y
    cases s : f.operands.size <;> simp_all <;> grind
  · have go : ∀ ph, (shapeOf E f.variant = .fixed → ph = .address) →
        Ends' c read P ⟨ph, [], f.operands.imm⟩ := fun ph fx => by
      have rdy : E.contains .operand = false → Ready f ⟨ph, [], f.operands.imm⟩ := by
        simp only [Ready, shapeOf] at *; grind
      obtain ⟨i, q, a, x, y⟩ := h f c ⟨ph, [], _⟩ [] car (fun e => rdy (by simp_all))
        (List.append_nil _).symm
      have r : Ready f q := by have := y.phase; simp only [Ready] at *; grind
      exact ⟨i, q, a, x, (ready r).trans y.imm, c.spent r (fun g e => y.uses g (by simp [e])) b6⟩
    by_cases k : shapeOf E f.variant = .fixed
    · have := c.settle (t := f.variant.tuple) (xs := f.operands.imm) (b3 k) (fx k)
      simpa only [Ends', Reads, Ctx.state, this] using go .address fun _ => rfl
    · exact go ph fun e => absurd e k

/-- Only the listed instructions have forms that need Intel, NOTRACK or a missing feature. -/
def portable (E : Slots) (v : Variant) : Instr → Bool
  | .svm .skinit | .confidential .tdcall => true
  | .branch (.jmpIndirect ..) | .branch (.callIndirect ..) => !E.contains .fails
  | .move (.extend .signed ..) => !E.contains .fails && !E.contains .noTrack
  | _ => !E.contains .fails && !E.contains .noTrack && v.conditions.all (· != .intel)

structure Good (i : Instr) (fs : List Form) : Prop where
  all : ∀ f ∈ fs, ∀ n d bs, f.bytes n d = some bs → decodeBytes d bs = some i
  slots : ∀ f ∈ fs, ∃ E, Only E f.operands ∧ portable E f.variant i

variable {i : Instr} {fs gs : List Form} {read rows o}

theorem Good.nil : Good i [] := ⟨fun _ h => (nomatch h), fun _ h => nomatch h⟩
theorem Good.append (x : Good i fs) (y : Good i gs) : Good i (fs ++ gs) :=
  ⟨fun f h => (List.mem_append.1 h).elim (x.all f) (y.all f),
    fun f h => (List.mem_append.1 h).elim (x.slots f) (y.slots f)⟩
theorem Good.onlyIf {b} (x : b = true → Good i fs) : Good i (onlyIf b fs) := by
  cases b; exact .nil; exact x rfl

theorem Good.onlyIfAnd {a b} (h : Good i (Encode.onlyIf a (Encode.onlyIf b fs))) :
    Good i (Encode.onlyIf (a && b) fs) := by cases a <;> exact h

theorem Good.onlyIfEq [DecidableEq α] {g : α → Instr} {forms : α → List Form} {a b}
    (h : Good (g b) (forms b)) : Good (g a) (Encode.onlyIf (a == b) (forms a)) :=
  .onlyIf fun e => eq_of_beq e ▸ h

/-! Lenient processors -/

theorem patient_invalid (bs) : (Parser.invalid : Parser α).patient bs = true := by cases bs <;> rfl

theorem patient_intel {s} (bs) (k : (s.head.opcodeKey == 0x0FAE && s.head.pp == .p66) = false) :
    (onSomeIntel s).patient bs := by
  simp only [onSomeIntel, bind_apply, pure_apply, head, state, Parser.bind, DecodeM.require, k]
  exact patient_invalid _

theorem patient_fed {p : Parser α} {bs a} (e : p.feed bs = some (a, [])) : p.patient bs := by
  induction p generalizing bs with
  | next j ih => cases bs; rfl; exact ih _ e
  | _ => cases bs <;> first | rfl | cases e

theorem patient_bind {p : Parser α} {k : α → Parser β} {bs a} (e : p.feed bs = some (a, [])) :
    (p.bind k).patient bs := by
  induction p generalizing bs with
  | next j ih => cases bs; rfl; exact ih _ e
  | _ => cases bs <;> first | rfl | cases e

theorem ret_of_feed {p : Parser α} {x} (e : p.feed [] = some x) : p = .ret x.1 := by
  cases p <;> cases e; rfl

theorem allHold_read {s m} (e : s.head.modrm = some m) :
    (cs : List When) → run (allHold cs) s [] = some ((cs.all (test s.dialect s.head m), s), [])
  | [] => rfl
  | x :: cs => by
    have : run x.holds s [] = some ((test s.dialect s.head m x, s), []) := by
      rw [run_holds, run_modrm e]
      split; rfl; rw [test_free (by simp_all)]
    simp only [allHold, run_bind, this, Option.bind_some, List.all_cons]
    cases test s.dialect s.head m x
    · rfl
    · exact allHold_read e cs

theorem firstFit_none {s m} (e : s.head.modrm = some m) : (cands : List (Variant × DecodeM Instr)) →
    (∀ x ∈ cands, x.1.conditions.all (test s.dialect s.head m) = false) →
      firstFit cands s = .invalid
  | [], _ => rfl
  | x :: rest, h => by
    simp only [firstFit, bind_apply, ret_of_feed (allHold_read e _), h x (.head _), Parser.bind]
    exact firstFit_none e rest fun y k => h y (.tail _ k)

theorem allHold_fresh {s} (e : s.head.modrm = none) (b : s.head.evexB = false) : (cs : List When) →
    allHold cs s = .next (fun m => allHold cs (withModrm s m)) ∨
      ∃ a, allHold cs s = .ret (a, s) ∧ ∀ m, allHold cs (withModrm s m) = .ret (a, withModrm s m)
