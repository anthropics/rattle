






















































      (.operand, .modrm), (.notReg, .memory)] := by decide) : T.contains r := by
      (fun s => T.contains s || !U.contains s) &&
      Bool.false_or, Nat.zero_add] using j
      Bool.or_eq_false_iff] at *
      Bool.or_false, Nat.add_zero] using i
      clear i1 i8 <;> generalize T.contains = t, U.contains = u at * <;> grind
      fun n h => steady_more (m _ nofun nofun) (m _ nofun nofun) (i8 n h)⟩, i9⟩ <;>
      fun s a b => by have := m s a b; grind
      keep T s (get a) empty)
      List.forall_mem_cons] at i k ⊢
      U.contains s = T.contains s := fun s a b => by have := m s a b; grind
    (!T.contains .length || o.length.isSome || o.needs.any Need.legacy) &&
    (!T.contains .notReg || o.rm.any (·.isMemory)) &&
    (e : fields U a = fields U b) :
    (e : get { fields T a with imm := keep T .imm a.imm [], needs := a.needs } =
    (fun h => by simp (disch := decide) [align, in_seq, no_low x h, h, -List.contains_eq_mem])
    (h : T.contains s) : U.contains s := by
    (j : (lows U).contains b.low) : (lows (seq T U)).contains (a.low + b.low) := by
    (j : Encode.marked U b) : Encode.marked (seq T U) (a.merge b) := by
    (k : T.contains s = false) : get a = empty := by rw [← l.within, e, keep, k]; rfl
    (l : e = some .legacy → a.needs.any Need.legacy) : Only U a := by
    (l : T.contains .fails → U.contains .fails) (e : n.steady T) : n.steady U := by
    (m : (s, r) ∈ [(Slot.size, Slot.w), (.memory, .operand), (.memory, .seg), (.operand, .rm),
    (T.contains .broadcast || !U.contains .broadcast || !T.contains .memory || e.any (· != .evex))
    (T.contains .immFirst || !T.contains .operand && U.contains .immFirst) := by
    (T.contains .length || !U.contains .length || e == some .legacy) &&
    (T.contains .memory || !o.rm.any (·.isMemory)) &&
    (T.contains .static || !o.rounding.any isStatic) &&
    (T.contains .vsib || o.rm.all (·.vectorIndex.isNone)) &&
    (y.clear (·.rounding) none rfl)
    [.low2, .even, .odd, .low8, .low16].all (implies T · [.low])
    [.operand, .notReg, .low, .low2, .odd, .low8, .low16].all
    align T = 1 ∧ align (seq T U) = align U ∨ align U = 1 ∧ align (seq T U) = align T :=
    and_self]
    broadcast := keep T .broadcast o.broadcast false, nd := keep T .nd o.nd false,
    cases a
    cases a; cases b
    clear i1 j1 i8 j8 <;> generalize T.contains = t, U.contains = u at * <;> grind
    exact implies_seq (by simp only [x]) (by simp only [y]) (by decide)
    fields T (a.merge b) = fields T a ∧ fields T (b.merge a) = fields T a := by
    fields T a = fields T b := by
    fun h => by simp (disch := decide) [align, in_seq, no_low y h, h, -List.contains_eq_mem]
    fun n m => steady_more (seq_left nofun) (seq_left nofun) (i8 n m),
    fun n m => steady_more (seq_right nofun) (seq_right nofun) (j8 n m)⟩, ?_⟩ <;>
    grind
    have : ∀ s, s ≠ .notReg → s ≠ .vexOnly → U.contains s = false → T.contains s = false :=
    have := x.3
    have := y.3
    have y := y.2
    implies (seq T U) s r := by
    implies T .notReg [.memory] && implies T .vsib [.memory] && implies T .loose [.operand] &&
    implies T .operand [.rm, .modrm] && implies T .broadcast [.memory] &&
    implies T .static [.rounding] && implies T .immFirst [.imm] &&
    length := keep T .length o.length none, rounding := keep T .rounding o.rounding none,
    List.all_append, Bool.and_eq_true, List.all_eq_true] at *
    mask := keep T .mask o.mask none, w := keep T .w o.w false, lock := keep T .lock o.lock false,
    nomatch h.symm.trans (formed_at x.formed e)),
    noTrack := keep T .noTrack o.noTrack false, zeroing := keep T .zeroing o.zeroing false,
    o.needs.all (Need.steady T) && !(o.size.isSome && o.w)
    obtain ⟨⟨⟨-, k1, k2, -⟩, k3⟩, -⟩ := k
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨i1, i2⟩, i3⟩, i4⟩, i5⟩, i6⟩, i7⟩, i8⟩, i9⟩ := i
    Operands.merge] at *
    recorded := keep T .recorded o.recorded none, imm := [], needs := [] }
    refine ⟨⟨⟨⟨⟨⟨⟨⟨i1, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩,
    reg := keep T .reg o.reg none, vvvv := keep T .vvvv o.vvvv none, rm := keep T .rm o.rm none,
    seg := keep T .seg o.seg none, rep := keep T .rep o.rep none, low := keep T .low o.low 0,
    simp (disch := decide) only [fields, Operands.mk.injEq, keep_self, Operands.merge, in_seq,
    simp +contextual [x, this, -List.contains_eq_mem]
    simp +contextual only [x, y, Option.or_none, List.append_nil, and_self, implies_true]
    simp only [Encode.marked, (widens_low k).1, widens, Bool.and_eq_true, List.all_eq_true,
    simp only [fields, Operands.mk.injEq, keep_self] at *
    simp only [Operands.merge, List.any_append] at *
    T.all (fun s => U.contains s || s == .notReg || s == .vexOnly && e == some .vex) &&
    T.contains .odd = false ∧ T.contains .low8 = false ∧ T.contains .low16 = false := by
    T.contains s = false ∨ U.contains s = false := by
    x.clear (·.w) false rfl h⟩
   .zeroing, .broadcast, .nd, .recorded]
  (apart_at k .low).imp
  (apart_at k .rm).imp (x.clear (·.rm) none rfl) (y.clear (·.rm) none rfl)
  (lows T).contains o.low && T.contains .operand == o.rm.any (!·.bare) &&
  /-- A rounding mode may be written; the length bits must be clear; EVEX is excluded; prefixes
  /-- Constants are read; one is read before the reader has read an operand. -/
  /-- ModRM is read; so is the whole operand that it names. -/
  /-- The low bits of the opcode: one bit, a bit that is clear or set, three bits or four. -/
  /-- The operand may be in memory; is in memory; may have a vector index; may differ in kind from
  [.size, .addr, .seg, .rep, .low, .reg, .vvvv, .rm, .length, .rounding, .mask, .w, .lock, .noTrack,
  and_intros <;> first | trivial |
  cases b
  cases n <;> simp only [Need.steady] at * <;> grind
  deriving DecidableEq
  else if T.contains .low2 then [0, 1] else if T.contains .odd then [1] else [0]
  formed : wellFormed T
  have : ∀ s, s ≠ .notReg → s ≠ .vexOnly → (T.contains s || !U.contains s) →
  have m := fun s => @widens_more T U e s k
  have m := fun s => @widens_more T U e s k
  have q := (apart_at k .rounding).imp (x.clear (·.rounding) none rfl)
  have r := x.one_rm y k
  have w := (apart_at k .w).imp x.unsized y.unsized
  have y := y.2
  if T.contains .low16 then 16 else if T.contains .low8 then 8 else if T.contains .low then 2 else 1
  if T.contains .low16 then List.range 16 else if T.contains .low8 then List.range 8
  implies T .size [.w] && implies T .memory [.operand, .seg, .addr] &&
  marked : o.needs.any Need.never || marked T o
  must fail. -/
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨i1, i2⟩, i3⟩, i4⟩, i5⟩, i6⟩, i7⟩, i8⟩, i9⟩ := i
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨j1, j2⟩, j3⟩, j4⟩, j5⟩, j6⟩, j7⟩, j8⟩, j9⟩ := j
  rcases apart_at k .low with h | h
  rcases m with m | m | m | m | m | m | m <;> simp_all
  refine ⟨by simp_all [widens], ?_, ?_⟩
  refine ⟨formed_seq x.1 y.1, ?_, ?_⟩
  refine ⟨⟨⟨⟨⟨⟨⟨⟨x.lows_both y k i1 j1, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩,
  rw [in_seq n, e, Bool.or_true]
  rw [in_seq n, e]; rfl
  simp (disch := decide) only [Encode.marked, in_seq, Operands.merge, List.any_append,
  simp (disch := simp only [k, ne_eq, reduceCtorEq, not_false_eq_true]) only [lows, align, this,
  simp +contextual [y, k, -List.contains_eq_mem]
  simp +contextual only [e, k, implies_true, and_self]
  simp [Operands.merge, Option.or_assoc, Bool.or_assoc, Nat.add_assoc]
  simp only [fields, Operands.mk.injEq, keep_same, fieldSlots, List.forall_mem_cons] at *
  simp only [fields, Operands.mk.injEq, keep_same, keep_self, fieldSlots, List.forall_mem_cons,
  simp only [implies, seq] at *
  simp only [wellFormed, Bool.and_eq_true, List.all_cons, List.all_nil] at *
  simp only [wellFormed, implies, Bool.and_eq_true, List.mem_cons, Prod.mk.injEq] at k m
  simp only [wellFormed, implies, List.all_cons, h] at k; simp_all
  simp only [widens, Bool.and_eq_true, List.all_cons] at k
  simp only [widens, Bool.and_eq_true, List.all_eq_true] at k
  simpa [n, v] using k.1.1.1.2 s (by simpa using h)
  simpa using List.all_eq_true.1 k s m
  split <;> simp at * <;> grind
  T ++ if T.contains .operand then U.filter (· != .immFirst) else U
  tell MMX apart; the line is for registers; it is for 64-bit mode and does not set W; a condition
  the one that was read. -/
  unfold keep; cases T.contains s <;> simp
  unfold keep; cases T.contains s <;> simp [eq_comm]
  unfold seq; split <;> simp [n]
  unfold seq; split <;> simp_all
  wellFormed U &&
  within : { fields T o with imm := keep T .imm o.imm [], needs := o.needs } = o
  x.both y (Bool.and_eq_true_iff.1 k).1
  { size := keep T .size o.size none, addressSize := keep T .addr o.addressSize none,
  | .either c e => stable c && stable e
  | .encoding .legacy | .mmx => true
  | .fails c => stable c && T.contains .fails
  | .holds c => stable c
  | .impossible => true
  | .mandatory _ | .noRep | .lengthIn _ | .hasUnless512 _ | .intel => false
  | .notMmx => T.contains .split
  | .static _ => true
  | [] => blank_merge.symm
  | _ => false
  | _ => false
  | _ => false
  | _ => true
  | _ => true
  | imm | immFirst
  | low2 | even | odd | low8 | low16
  | memory | notReg | vsib | loose
  | modrm | operand
  | size | addr | seg | rep | low | reg | vvvv | rm | length | rounding | mask | w | lock | noTrack
  | static | noLength | vexOnly | split | isReg | long | fails
  | x :: xs => (congrArg x.merge (merge_join xs)).trans merge_assoc.symm
  | zeroing | broadcast | nd | recorded
  · have := x.marked_both y k
  · have x := x.2
  · have x := x.2
  · refine Bool.or_eq_true_iff.2 ((Bool.or_eq_true_iff.1 x.3).imp id fun i => ?_)
  · simpa (disch := decide) only [lows, in_seq, no_low x.formed h, x.clear (·.low) 0 rfl h,
  · simpa (disch := decide) only [lows, in_seq, no_low y.formed h, y.clear (·.low) 0 rfl h,
  ⟨k, by simp [fields, keep, Encode.impossible, needing, Encode.blank], rfl⟩
  ⟨x.clear (·.size) none rfl (Bool.eq_false_iff.2 fun e =>
-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-! What a reader and its writer touch. -/
/-- One reader after another. -/
/-- The fields in `T`. -/
/-- The need does not depend on byte 66 or rounding control, unless marked, nor ask for Intel. -/
/-- What holds for `T` holds for `U`, in a branch with encoding `e`. -/
/-- What the marks say of operands that can be written. -/
@[expose] public section
abbrev immSlots : Slots := [.imm, .immFirst]
abbrev inRmSlots : Slots := [.rm, .operand, .modrm]
abbrev maskSlots : Slots := [.mask, .zeroing]
abbrev memSlots : Slots := .notReg :: rmSlots
abbrev regSlots : Slots := [.reg, .modrm]
abbrev rmSlots : Slots := [.rm, .operand, .modrm, .memory, .seg, .addr]
abbrev sizeSlots : Slots := [.size, .w]
abbrev Slots := List Slot
def align (T : Slots) : Nat :=
def apart (T U : Slots) : Bool := fieldSlots.all fun s => !(T.contains s && U.contains s)
def fields (T : Slots) (o : Operands) : Operands :=
def fieldSlots : Slots :=
def follows (T U : Slots) : Bool := apart T U && !(T.contains .immFirst && U.contains .modrm)
def implies (T : Slots) (s : Slot) (rest : Slots) : Bool := !T.contains s || rest.all T.contains
def isStatic : Rounding → Bool
def keep {α : Type} (T : Slots) (s : Slot) (x empty : α) : α := if T.contains s then x else empty
def lows (T : Slots) : List Nat :=
def marked (T : Slots) (o : Operands) : Bool :=
def Need.legacy : Need → Bool
def Need.never : Need → Bool
def Need.steady (T : Slots) : Need → Bool
def RmField.bare (x : RmField) : Bool := !x.isRegister && !x.isMemory
def seq (T U : Slots) : Slots :=
def stable : When → Bool
def wellFormed (T : Slots) : Bool :=
def widens (e : Option Encoding) (T U : Slots) : Bool :=
end X86.Encode
inductive Slot
module
namespace X86.Encode
open Insn Decode
public import X86.Encode.Field
structure Only (T : Slots) (o : Operands) : Prop where
theorem align_seq (x : wellFormed T) (y : wellFormed U) (k : apart T U) :
theorem apart_at (k : apart T U) (s) (m : s ∈ fieldSlots := by decide) :
theorem blank_merge : blank.merge a = a := by simp [Operands.merge, blank]
theorem fields_less (k : ∀ s ∈ fieldSlots, T.contains s → U.contains s)
theorem fields_merge (y : Only U b) (k : ∀ s ∈ fieldSlots, T.contains s → U.contains s = false) :
theorem first_seq : (seq T U).contains .immFirst =
theorem formed_at {s r} (k : wellFormed T) (h : T.contains s)
theorem formed_seq (x : wellFormed T) (y : wellFormed U) : wellFormed (seq T U) := by
theorem implies_seq {s r} (x : implies T s r) (y : implies U s r) (n : .immFirst ∉ r) :
theorem in_seq {s} (n : s ≠ .immFirst) : (seq T U).contains s = (T.contains s || U.contains s) := by
theorem keep_same {α s} {x y e : α} : keep T s x e = keep T s y e ↔ (T.contains s → x = y) := by
theorem keep_self {α s} {x e : α} : keep T s x e = x ↔ (T.contains s = false → x = e) := by
theorem merge_assoc {c} : (a.merge b).merge c = a.merge (b.merge c) := by
theorem merge_blank : a.merge blank = a := by simp [Operands.merge, blank]
theorem merge_join : (xs : List Operands) → xs.foldr Operands.merge a = (join xs).merge a
theorem no_low (k : wellFormed T) (h : T.contains .low = false) : T.contains .low2 = false ∧
theorem Only.blank : Only [] blank := ⟨rfl, rfl, rfl⟩
theorem Only.both (x : Only T a) (y : Only U b) (k : apart T U) : Only (seq T U) (a.merge b) := by
theorem Only.clear {s β} (l : Only T a) (get : Operands → β) (empty : β)
theorem Only.impossible (k : wellFormed T) : Only T impossible :=
theorem Only.lows_both (x : Only T a) (y : Only U b) (k : apart T U) (i : (lows T).contains a.low)
theorem Only.marked_both (x : Only T a) (y : Only U b) (k : apart T U) (i : Encode.marked T a)
theorem Only.merge (x : Only T a) (y : Only U b) (k : follows T U) : Only (seq T U) (a.merge b) :=
theorem Only.one_rm (x : Only T a) (y : Only U b) (k : apart T U) : a.rm = none ∨ b.rm = none :=
theorem Only.unsized (x : Only T a) (h : T.contains .w = false) : a.size = none ∧ a.w = false :=
theorem Only.widen {e} (x : Only T a) (k : widens e T U)
theorem seq_left {s} (n : s ≠ .immFirst) (e : T.contains s) : (seq T U).contains s := by
theorem seq_right {s} (n : s ≠ .immFirst) (e : U.contains s) : (seq T U).contains s := by
theorem steady_more {n : Need} (k : T.contains .split → U.contains .split)
theorem widens_low {e} (k : widens e T U) : lows U = lows T ∧ align U = align T := by
theorem widens_more {e s} (k : widens e T U) (n : s ≠ .notReg) (v : s ≠ .vexOnly)
variable {T U : Slots} {a b : Operands}
