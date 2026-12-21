-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
module

public import X86.Proofs.Encode.Yields

/-! From what a line yields to a form that can be written. -/

@[expose] public section
namespace X86.Encode
open Insn Decode DecodeM

def isBytes : TupleType → Bool
  | .bytes _ => true
  | _ => false

def isPrefix : When → Bool
  | .mandatory _ | .noRep => true
  | _ => false

def firstLength (v : Variant) : Length := (v.conditions.findSome? shortest).getD .v128
def digitOf (v : Variant) : Nat := ((v.conditions.findSome? regBits).getD (.plain 0)).number
def rmOf (v : Variant) : Option RmField := v.conditions.findSome? rmBits

/-- A condition of the form follows from those that held. -/
def settled (E : Slots) (known : List When) (v : Variant) (c : When) : Bool :=
  match c with
  | .digit n => !E.contains .reg && digitOf v == n && (known.contains c || !E.contains .recorded)
  | .modrm n => known.contains c && !E.contains .reg && !E.contains .rm &&
      0xC0 + 8 * digitOf v + ((rmOf v).getD (.reg (.plain 0))).register.number == n
  | .rexB | .locked => false
  | .register => !E.contains .memory || known.contains c && !E.contains .loose
  | .memory => E.contains .notReg || known.contains c && E.contains .operand && !E.contains .loose
  | .lengthIn lengths => known.contains c && (E.contains .length && v.encoding != .legacy ||
      lengths.contains (firstLength v) && lengths.all ((firstLength v).code ≤ᵇ ·.code))
  | .hasUnless512 _ => known.contains c && E.contains .length && v.encoding != .legacy
  | _ => known.contains c

/-- The form with this opcode can stand for what variant `u` of opcode `key` read. -/
def stands (E : Slots) (key : Nat) (u : Variant) (code : Nat) (v : Variant) : Bool :=
  code + key % align E == key && v.encoding == u.encoding && v.tuple == u.tuple &&
    v.conditions.all (settled E u.conditions v) && digitOf v <ᵇ 8 &&
    (E.contains .operand || (rmOf v).isNone || u.conditions.any (readsModrm false)) &&
    (!E.contains .memory ||
      (isBytes v.tuple || !E.contains .loose && (E.contains .length && v.encoding != .legacy ||
        u.conditions.contains (.lengthIn [firstLength v]))) &&
      (E.contains .broadcast || (broadcastBytes v.tuple).isNone)) &&
    (!E.contains .rounding || E.contains .operand && !E.contains .loose) &&
    (!E.contains .rep || v.encoding == .legacy && !v.conditions.any isPrefix) &&
    (!E.contains .split || !E.contains .rep &&
      v.conditions.contains (.mandatory (prefixIn v.conditions))) &&
    (!E.contains .recorded || !E.contains .loose && !E.contains .reg &&
      (v.conditions.findSome? regBits).isSome &&
      (E.contains .operand || v.conditions.any fun c => (regBits c).isSome && (rmBits c).isSome))

def isLengthIn : When → Bool
  | .lengthIn _ => true
  | _ => false

def allows (E : Slots) (u : Variant) : Bool :=
  (!E.contains .length || u.conditions.any isLengthIn) &&
    (!E.contains .vexOnly || u.encoding != .evex) &&
    (!E.contains .isReg || u.conditions.contains .register)

/-- An opcode and a variant. -/
abbrev Row := Nat × Variant

/-- Some row stands for each opcode and variant of the line. -/
def covers (E : Slots) (first count : Nat) (us : List Variant) (rows : List Row) : Bool :=
  (List.range' first count).all fun key => us.all fun u => rows.any fun (code, v) =>
    stands E key u code v

structure Picks (w : Seen) (first count : Nat) (us : List Variant) : Prop where
  variant : w.v ∈ us
  key : first ≤ w.h.opcodeKey ∧ w.h.opcodeKey < first + count

/-- One of the forms can be written, given the room that reading left. -/
structure Done (w : Seen) (E : Slots) (fs : List Form) (o : Operands) : Prop where
  out : ∀ n (seen : Bool), Only E o → Ok w E o n →
    (E.contains .operand || w.v.conditions.any (readsModrm false) → seen) →
    headLength w.h + flag seen + n ≤ maxLength → ∃ f ∈ fs, (f.bytes 0 w.d).isSome

variable {w : Seen} {E : Slots} {o : Operands} {fs gs : List Form} {first count us}

theorem prefixIn_mem : (cs : List When) →
    .mandatory (prefixIn cs) ∈ cs ∨ prefixIn cs = .np ∧ ∀ p, .mandatory p ∉ cs := by
  intro cs
  induction cs with
  | nil => simp [prefixIn]
  | cons c cs ih => cases c <;> simp_all [prefixIn]

theorem keep_eq {α s} {x empty : α} (e : keep E s x empty = x) (n : s ∉ E) : x = empty := by
  simp_all [keep]

theorem code_inj {a b : Length} (e : a.code = b.code) : a = b := by
  cases a <;> cases b <;> first | rfl | cases e
theorem code_lt (l : Length) : l.code < 3 := by cases l <;> decide

theorem rmOf_eq {v x} (e : rmOf v = some x) : ∃ n < 8, x = .reg (.plain n) := by
  obtain ⟨c, -, e⟩ := List.exists_of_findSome?_eq_some e
  cases c <;> cases e
  · exact ⟨_, Nat.mod_lt _ (by decide), rfl⟩
  · exact ⟨0, by decide, rfl⟩

theorem regBits_plain (v : Variant) :
    (v.conditions.findSome? regBits).getD (.plain 0) = .plain (digitOf v) := by
  unfold digitOf
  cases e : v.conditions.findSome? regBits; · rfl
  obtain ⟨c, -, e⟩ := List.exists_of_findSome?_eq_some e
  cases c <;> cases e <;> rfl

theorem key_parts {h : Head} (m : h.map < 8) :
    mapOf h.opcodeKey = h.map ∧ byte h.opcodeKey = h.opcode ∧
      h.opcodeKey % 256 = h.opcode.toNat := by
  have : h.opcode.toNat < 256 := h.opcode.isLt
  have low : h.opcodeKey % 256 = h.opcode.toNat := by simp only [Head.opcodeKey]; omega
  refine ⟨?_, BitVec.eq_of_toNat_eq (by simpa [byte] using low), low⟩
  have : h.opcodeKey / 256 = [0, 0x0F, 0x0F38, 0x0F3A].getD h.map h.map := by
    simp only [Head.opcodeKey]; omega
  rw [mapOf, this]
  revert m; generalize h.map = n; revert n; decide

theorem mandatory_parts {h} (t : Tidy h) (e : h.encoding = .legacy ∨ h.map = 4) :
    (h.mandatory = .p66 → h.prefix66) ∧ h.mandatory.rep = h.rep := by
  have : h.pp = .np ∨ h.prefix66 = (h.pp == .p66) ∧ h.rep = h.pp.rep :=
    e.imp (t.legacy · |>.1) (t.map4 · |>.2)
  revert this
  unfold Head.mandatory
  cases h.rep <;> cases h.prefix66 <;> cases h.pp <;> decide

theorem recorded_fields (a : Bits 3) (m : Byte) :
    Bits.field (n := 11) (a ++ m) 6 2 = m.field 6 2 ∧
      Bits.field (n := 11) (a ++ m) 0 3 = m.field 0 3 := by
  revert a m; decide +kernel

theorem byte_fields (m : Byte) : byte (64 * m.field 6 2 + 8 * m.field 3 3 + m.field 0 3) = m := by
  revert m; decide +kernel

/-- A head whose prefixes the other has too. -/
structure Below (d : Dialect) (a b : Head) : Prop where
  same : a.encoding = b.encoding ∧ a.map = b.map ∧ a.opcode = b.opcode
  flags : (a.lock → b.lock) ∧ (a.prefix67 → b.prefix67) ∧ (a.rex → b.rex) ∧ (a.rex2 → b.rex2) ∧
    (a.w → b.w) ∧ (a.evexB → b.evexB) ∧ (a.nd → b.nd)
  legacy : (a.prefix66 → b.prefix66) ∧ (a.rep ≠ .none → b.rep ≠ .none)
  seg : (a.seg = none ∨ a.seg = b.seg) ∧ (a.prefix3E → b.prefix3E)
  bits : a.r ≤ b.r ∧ a.x ≤ b.x ∧ a.b ≤ b.b ∧ a.x4 ≤ b.x4 ∧ a.v4 ≤ b.v4
  vvvv : (b.encoding = .legacy → a.vvvv = 0) ∧ (d.is64Bit = false → a.vvvv < 8)
  ll : b.evexB = false → a.ll.toNat ≤ b.ll.toNat
  mask : b.encoding ≠ .evex → a.aaa = 0#3 ∧ a.z = false

theorem Below.valid {a} (k : Below w.d a w.h) : headValid w.d a := by
  obtain ⟨⟨en, mp, op⟩, _, -, _, _, _, ll, _⟩ := k
  have v := w.parsed.valid
  have := w.parsed.v4; have := w.high
  have : w.h.evexB = false → w.h.ll = 0#2 → a.ll = 0#2 := by
    intro b z; have := ll b; apply BitVec.eq_of_toNat_eq; simp_all [Bits.toNat]
  have al : a.allowsRex2 = w.h.allowsRex2 := by simp only [Head.allowsRex2, Head.opcodeKey, mp, op]
  have ar : Head.allowsRex2 { w.h with vvvv := 0, v4 := 0 } = w.h.allowsRex2 := rfl
  simp only [headValid, escapeValid, noEvexFields, en, mp, al, ar] at *
  cases e : w.h.encoding <;> simp [e] at * <;> grind

theorem flag_le : ∀ {a b : Bool}, (a → b) → flag a ≤ flag b := by decide

theorem Below.length {a} (k : Below w.d a w.h) : headLength a ≤ headLength w.h := by
  obtain ⟨⟨en, mp, -⟩, ⟨lock, p67, rex, _, _, -⟩, ⟨p66, rep⟩, seg, _, -⟩ := k
  have : w.h.encoding = .legacy → w.h.rex2 → w.h.map < 2 := by
    have := w.parsed.valid
    intro e r; simp_all [headValid, escapeValid]
  have := flag_le lock; have := flag_le p67; have := flag_le rex; have := flag_le p66
  have : flag (a.prefix3E || a.seg.isSome) ≤ flag (w.h.prefix3E || w.h.seg.isSome) :=
    flag_le (by grind)
  have : flag (a.rep != .none) ≤ flag (w.h.rep != .none) := flag_le (by simpa using rep)
  have := flag_lt a.rex
  simp only [headLength, prefixCount, en, mp]
  cases e : w.h.encoding <;> grind

/-- What `stands`, `Only` and `Ok` say of a form. -/
structure Fits (w : Seen) (E : Slots) (f : Form) (n : Nat) : Prop where
  key : f.opcode + w.h.opcodeKey % align E = w.h.opcodeKey
  encoding : f.variant.encoding = w.h.encoding
  tuple : f.variant.tuple = w.v.tuple
  settles : ∀ c ∈ f.variant.conditions, settled E w.v.conditions f.variant c
  digit : digitOf f.variant < 8
  seen : .operand ∈ E ∨ rmOf f.variant = none ∨ w.v.conditions.any (readsModrm false)
  scale : .memory ∈ E → (isBytes w.v.tuple ∨ .loose ∉ E ∧ (.length ∈ E ∧ w.h.encoding ≠ .legacy ∨
    .lengthIn [firstLength f.variant] ∈ w.v.conditions)) ∧
    (.broadcast ∈ E ∨ broadcastBytes w.v.tuple = none)
  rounding : .rounding ∈ E → .operand ∈ E ∧ .loose ∉ E
  rep : .rep ∈ E → ∀ c ∈ f.variant.conditions, isPrefix c = false
  split : .split ∈ E → .mandatory (prefixIn f.variant.conditions) ∈ f.variant.conditions
  recorded : .recorded ∈ E → .loose ∉ E ∧ (∃ c ∈ f.variant.conditions, (regBits c).isSome) ∧
    (.operand ∈ E ∨ ∃ c ∈ f.variant.conditions, (regBits c).isSome ∧ (rmBits c).isSome)
  only : Only E f.operands
  ok : Ok w E f.operands n

theorem Fits.of {code v n} (k : stands E w.h.opcodeKey w.v code v) (only : Only E o)
    (ok : Ok w E o n) : Fits w E ⟨code, v, o⟩ n := by
  simp [stands, w.encoding, ← Decidable.imp_iff_not_or] at k
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨a, b⟩, c⟩, d⟩, e⟩, f⟩, g⟩, h⟩, i⟩, j⟩, l⟩ := k
  rw [b, c] at g
  exact ⟨a, b, c, d, e, by simpa [or_assoc] using f, g, h, fun x => (i x).2, fun x => (j x).2,
    fun x => ⟨(l x).1.1.1, (l x).1.2, (l x).2⟩, only, ok⟩

namespace Fits
variable {f : Form} {n : Nat} (k : Fits w E f n)
include k

theorem marks : (.operand ∈ E ↔ f.operands.rm.any (!·.bare)) ∧
    (f.operands.rm.any (·.isMemory) → .memory ∈ E) ∧
    (.notReg ∈ E → f.operands.rm.any (·.isMemory)) ∧
    (.length ∈ E → w.h.encoding ≠ .legacy → f.operands.length.isSome) := by
  have never : f.operands.needs.any Need.never = false := by
    rw [List.any_eq_false]
    intro x m; have := k.ok.needs x m
    cases x <;> simp_all [Need.never, Granted]
  have legacy : f.operands.needs.any Need.legacy → w.h.encoding = .legacy := by
    rw [List.any_eq_true]
    rintro ⟨x, m, e⟩; have := k.ok.needs x m
    unfold Need.legacy at e
    split at e <;> simp_all [Granted, isMmx]
  have := k.only.marked
  simp only [never, marked, ← List.contains_iff_mem] at *
  grind

theorem formed : (.memory ∈ E → .operand ∈ E) ∧ (.operand ∈ E → .rm ∈ E) := by
  have := k.only.formed
  simp [wellFormed, implies] at this
  grind

theorem absent : (.reg ∉ E → f.operands.reg = none) ∧ (.rm ∉ E → f.operands.rm = none) ∧
    (.rep ∉ E → f.operands.rep = none) ∧ (.rounding ∉ E → f.operands.rounding = none) ∧
    (.broadcast ∉ E → f.operands.broadcast = false) ∧
    (.recorded ∉ E → f.operands.recorded = none) :=
  have e := k.only.within
  ⟨keep_eq (congrArg (·.reg) e), keep_eq (congrArg (·.rm) e), keep_eq (congrArg (·.rep) e),
    keep_eq (congrArg (·.rounding) e), keep_eq (congrArg (·.broadcast) e),
    keep_eq (congrArg (·.recorded) e)⟩

theorem key_eq : f.opcodeKey = w.h.opcodeKey := by
  have x := k.key; have y := k.ok.low; have := (key_parts w.parsed.tidy.map).2.2
  have : align E = 16 ∨ align E = 8 ∨ align E = 2 ∨ align E = 1 := by unfold align; grind
  unfold Form.opcodeKey
  rcases this with a | a | a | a <;> rw [a] at x y <;> omega

theorem map : mapOf f.opcodeKey = w.h.map := k.key_eq ▸ (key_parts w.parsed.tidy.map).1
theorem opcode : byte f.opcodeKey = w.h.opcode := k.key_eq ▸ (key_parts w.parsed.tidy.map).2.1

theorem pre {p} (e : .mandatory p ∈ f.variant.conditions) : w.h.mandatory = p := by
  simpa [test] using w.holds (.mandatory p) (by simpa [settled] using k.settles _ e)

theorem narrow (e : f.operands.size.any fun s => (s == .b16) != (w.d.mode.codeSize == .b16)) :
    w.h.prefix66 :=
  let ⟨s, a, b⟩ := (Option.any_eq_true ..).1 e
  k.ok.size s a b

theorem prefixes : ((f.head w.d).prefix66 → w.h.prefix66) ∧
    ((f.head w.d).rep ≠ .none → w.h.rep ≠ .none) := by
  have a : prefixIn f.variant.conditions = .np ∨ w.h.mandatory = prefixIn f.variant.conditions :=
    (prefixIn_mem _).elim (.inr <| k.pre ·) (.inl ·.1)
  have := mandatory_parts w.parsed.tidy; have := k.narrow; have := k.ok.rep
  have : MandatoryPrefix.np.rep = .none ∧ MandatoryPrefix.p66.rep = .none := ⟨rfl, rfl⟩
  simp only [Form.head, k.map, k.encoding] at *
  cases q : f.operands.rep <;> grind

theorem mandatory (e : .mandatory (prefixIn f.variant.conditions) ∈ f.variant.conditions) :
    (f.head w.d).mandatory = w.h.mandatory := by
  have rep := k.absent.2.2.1 fun r => by simpa [isPrefix] using k.rep r _ e
  have t := w.parsed.tidy
  have := (t.legacy · |>.1); have := t.map4; have := t.vector; have := k.narrow
  simp only [Form.head, k.map, k.encoding, rep, ← k.pre e, Head.mandatory] at *
  generalize Option.any _ f.operands.size = z at *
  by_cases w.h.map = 4 <;> cases e : w.h.encoding <;> cases r : w.h.rep <;>
    cases x : w.h.prefix66 <;> cases y : w.h.pp <;> cases z <;> simp_all [MandatoryPrefix.rep]

theorem wide (e : (f.head w.d).w) : w.h.w := by
  simp only [Form.head, Bool.or_eq_true, List.any_eq_true] at e
  rcases e with e | ⟨c, m, e⟩
  · exact k.ok.wide e
  · have := w.holds c
    have := k.settles c m
    unfold setsW at e
    split at e <;> simp_all [settled, test, wAllows]

theorem reg : RegOk w f.reg := by
  unfold Form.reg
  cases e : f.operands.reg
  · rw [Option.none_or, regBits_plain]; exact ⟨rfl, within_low k.digit _⟩
  · exact k.ok.reg _ e

omit k in
theorem rm_cases (f : Form) : f.operands.rm = some f.rm ∨ f.operands.rm = none ∧
    (f.rm = .inOpcode (.plain 0) ∨ rmOf f.variant = some f.rm ∧ ∃ n < 8,
      f.rm = .reg (.plain n)) := by
  unfold Form.rm
  cases f.operands.rm; rotate_left; · exact .inl rfl
  refine .inr ⟨rfl, ?_⟩
  cases e : f.variant.conditions.findSome? rmBits
  · exact .inl rfl
  · exact .inr ⟨e, rmOf_eq e⟩

theorem rm : f.rm.register.fits w.d w.h ∧ Within f.rm.baseNumber w.h.b ∧
    Within f.rm.indexNumber (w.h.x + w.h.x4) ∧ (∀ r, f.rm.vectorIndex = some r → VvvvOk w r) ∧
    f.rm.base = f.operands.rm.bind (·.base) ∧ f.rm.isMemory = f.operands.rm.any (·.isMemory) := by
  rcases rm_cases f with e | ⟨e, a | ⟨-, n, lt, a⟩⟩ <;> rw [e]
  · obtain ⟨_, -, x⟩ := k.ok.rm
    exact ⟨(x _ e).fits, (x _ e).base, (x _ e).index, (x _ e).vector, rfl, rfl⟩
  · rw [a]; exact ⟨rfl, within_low (by decide) _, within_low (by decide) _, nofun, rfl, rfl⟩
  · rw [a]; exact ⟨rfl, within_low lt _, within_low (Nat.succ_pos 7) _, nofun, rfl, rfl⟩

theorem operand (e : .operand ∈ E) : f.operands.rm = some f.rm ∧ f.rm.bare = false := by
  have := k.marks.1.1 e
  rcases rm_cases f with a | ⟨a, -⟩ <;> simp_all

theorem kind (e : .operand ∈ E) (l : .loose ∉ E) :
    f.rm.isRegister = (w.m.field 6 2 == 3) ∧ f.rm.isMemory = !(w.m.field 6 2 == 3) := by
  obtain ⟨a, b⟩ := k.operand e
  obtain ⟨_, -, x⟩ := k.ok.rm
  rw [(x _ a).kind (by simpa using l) b]
  revert b; cases f.rm <;> simp [RmField.bare, RmField.isRegister, RmField.isMemory]

theorem vvvv : VvvvOk w f.vvvv := by
  unfold Form.vvvv
  cases e : f.operands.vvvv; rotate_left; · exact k.ok.vvvv _ e
  cases a : f.rm.vectorIndex; rotate_left; · exact k.rm.2.2.2.1 _ a
  exact ⟨rfl, Nat.zero_le _, fun _ => rfl, fun _ => Nat.succ_pos 7, rfl⟩

theorem rex : ((f.head w.d).rex → w.h.rex) ∧ ((f.head w.d).rex2 → w.h.rex2) := by
  have t := w.parsed.tidy
  have := t.legacy; have := t.map4; have := t.x; have := k.wide
  have := k.reg.2; have := k.rm.2.1; have := k.rm.2.2.1
  have nr : ∀ r : RegField, r.fits w.d w.h → r.needsRex → w.h.rex := by
    intro r; cases r <;> simp_all [RegField.fits, RegField.needsRex]
  have := nr _ k.reg.1; have := nr _ k.rm.1
  clear nr
  have := t.rex2
  have : .rex2 ∈ f.variant.conditions → w.h.rex2 :=
    fun e => w.holds .rex2 (by simpa [settled] using k.settles _ e)
  simp only [Form.head, k.map, k.encoding, Within, bit3, bit4] at *
  cases a : w.h.rex <;> cases b : w.h.rex2 <;> cases c : w.h.encoding <;>
    simp_all <;> omega

theorem regFits {r : RegField} (e : r.fits w.d w.h)
    (m : r.needsRex → f.reg.needsRex ∨ f.rm.register.needsRex) : r.fits w.d (f.head w.d) := by
  have := k.rex.1
  have := w.parsed.tidy.vector
  cases r <;> simp only [RegField.fits] at *
  · exact e
  · simp only [Form.head, k.map, k.encoding]
    rcases m rfl with m | m <;> cases c : w.h.encoding <;> simp_all
  · simp_all
  · rwa [show (f.head w.d).encoding = _ from k.encoding]

theorem override : f.segOverride = none ∨ f.segOverride = w.h.seg ∧ f.operands.seg = w.h.seg := by
  have := k.ok.seg
  show Option.filter (· != usualSeg f.rm.base) _ = _ ∨
    Option.filter (· != usualSeg f.rm.base) _ = _ ∧ _
  rw [k.rm.2.2.2.2.1]
  cases a : f.operands.seg <;> cases b : w.h.seg <;> simp_all [Option.filter, Decidable.em]

/-- The segment when 3E is among the prefixes. -/
theorem noTrack (e : f.operands.noTrack) :
    w.h.seg = if w.d.allSegments || !w.d.is64Bit then some .ds else none := by
  have := k.ok.noTrack e; have := w.parsed.prefix3E; have := w.parsed.valid
  cases a : w.d.allSegments <;> cases b : w.d.is64Bit <;> cases c : w.h.seg <;>
    simp_all [headValid]

theorem seg : ((f.head w.d).seg = none ∨ (f.head w.d).seg = w.h.seg) ∧
    ((f.head w.d).prefix3E → w.h.prefix3E ∧ w.h.seg.getD .ds = .ds) := by
  have := k.override; have := k.noTrack; have := k.ok.noTrack; have := w.parsed.ds
  simp only [Form.head]
  grind

theorem rounded (e : f.operands.rounding.isSome) :
    w.h.evexB ∧ lengthOf w.h w.m = 2 ∧ f.rm.isRegister := by
  have r := k.rounding (Decidable.by_contra fun n => by simp [k.absent.2.2.2.1 n] at e)
  simp [lengthOf, k.kind r.1 r.2, k.ok.rounding e]

theorem broadcast (e : f.operands.broadcast) :
    f.rm.isMemory ∧ w.h.evexB ∧ (broadcastBytes w.v.tuple).isSome := by
  have := k.ok.broadcast (by
    simpa using Decidable.by_contra fun n => by simp [k.absent.2.2.2.2.1 n] at e)
  simpa [e, k.rm.2.2.2.2.2] using this

theorem length : f.length.code = lengthOf w.h w.m ∨
    f.length = firstLength f.variant ∧ ¬(.length ∈ E ∧ w.h.encoding ≠ .legacy) := by
  have := k.marks.2.2.2
  unfold Form.length
  cases e : f.operands.length
  · exact .inr ⟨rfl, by simp_all⟩
  · exact .inl (k.ok.length _ e)

theorem length_le : f.length.code ≤ lengthOf w.h w.m := by
  rcases k.length with e | ⟨e, n⟩; · omega
  rw [e]
  cases a : f.variant.conditions.findSome? shortest
  · simp [firstLength, a]
  obtain ⟨c, m, a⟩ := List.exists_of_findSome?_eq_some a
  have := k.settles c m; have := w.holds c; have := k.encoding
  cases c <;> simp [shortest, settled, test] at * <;> grind

omit k in
theorem ll {d} (e : f.operands.rounding = none) : (f.head d).ll.toNat = f.length.code := by
  simp only [Form.head, Form.lengthBits, e]; cases f.length <;> rfl

theorem below : Below w.d (f.head w.d) w.h := by
  have t := w.parsed.tidy
  refine ⟨⟨k.encoding, k.map, k.opcode⟩, ⟨k.ok.lock, ?_, k.rex.1, k.rex.2, k.wide, ?_, k.ok.nd⟩,
    k.prefixes, ⟨k.seg.1, fun e => (k.seg.2 e).1⟩, ?_, ⟨k.vvvv.2.2.1, k.vvvv.2.2.2.1⟩, ?_, ?_⟩
  · intro e
    obtain ⟨s, a, b⟩ := (Option.any_eq_true ..).1 e
    exact k.ok.addr s a (by simpa using b)
  · exact fun e => (Bool.or_eq_true_iff.1 e).elim (k.broadcast · |>.2.1) (k.rounded · |>.1)
  · have := k.reg.2; have := k.rm.2.1; have := k.rm.2.2.1; have := k.vvvv.2.1
    have := t.r; have := t.x; have := t.b; have := t.x4; have := t.v4
    simp only [Form.head, Within, upper, bit3, bit4] at *
    omega
  · intro b
    rw [ll (by simpa [b] using k.rounded)]
    simpa [lengthOf, b] using k.length_le
  · intro e
    simpa [Form.head, e] using k.ok.mask

theorem shown : f.shownLength.code = lengthOf w.h w.m ∨
    f.shownLength = firstLength f.variant ∧ ¬(.length ∈ E ∧ w.h.encoding ≠ .legacy) := by
  unfold Form.shownLength
  split
  · exact .inl (k.rounded ‹_›).2.1.symm
  · exact k.length

theorem digit_eq (e : .reg ∉ E) : f.reg.number % 8 = digitOf f.variant := by
  rw [Form.reg, k.absent.1 e, Option.none_or, regBits_plain]
  exact Nat.mod_eq_of_lt k.digit

theorem fixed {b} (m : .modrm b ∈ f.variant.conditions) : w.m.toNat = b ∧ .rm ∉ E ∧
    ∃ r, f.rm = .reg r ∧ 0xC0 + 8 * (f.reg.number % 8) + r.number % 8 = b := by
  have s := k.settles _ m
  simp [settled] at s
