-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
module

public import X86.Encode.Field

/-! What a reader and its writer touch. -/

@[expose] public section
namespace X86.Encode
open Insn Decode

inductive Slot
  | size | addr | seg | rep | low | reg | vvvv | rm | length | rounding | mask | w | lock | noTrack
  | zeroing | broadcast | nd | recorded
  /-- Constants are read; one is read before the reader has read an operand. -/
  | imm | immFirst
  /-- ModRM is read; so is the whole operand that it names. -/
  | modrm | operand
  /-- The operand may be in memory; is in memory; may have a vector index; may differ in kind from
  the one that was read. -/
  | memory | notReg | vsib | loose
  /-- The low bits of the opcode: one bit, a bit that is clear or set, three bits or four. -/
  | low2 | even | odd | low8 | low16
  /-- A rounding mode may be written; the length bits must be clear; EVEX is excluded; prefixes
  tell MMX apart; the line is for registers; it is for 64-bit mode and does not set W; a condition
  must fail. -/
  | static | noLength | vexOnly | split | isReg | long | fails
  deriving DecidableEq

abbrev Slots := List Slot

def fieldSlots : Slots :=
  [.size, .addr, .seg, .rep, .low, .reg, .vvvv, .rm, .length, .rounding, .mask, .w, .lock, .noTrack,
   .zeroing, .broadcast, .nd, .recorded]

abbrev sizeSlots : Slots := [.size, .w]
abbrev regSlots : Slots := [.reg, .modrm]
abbrev inRmSlots : Slots := [.rm, .operand, .modrm]
abbrev rmSlots : Slots := [.rm, .operand, .modrm, .memory, .seg, .addr]
abbrev memSlots : Slots := .notReg :: rmSlots
abbrev maskSlots : Slots := [.mask, .zeroing]
abbrev immSlots : Slots := [.imm, .immFirst]

def keep {α : Type} (T : Slots) (s : Slot) (x empty : α) : α := if T.contains s then x else empty

/-- The fields in `T`. -/
def fields (T : Slots) (o : Operands) : Operands :=
  { size := keep T .size o.size none, addressSize := keep T .addr o.addressSize none,
    seg := keep T .seg o.seg none, rep := keep T .rep o.rep none, low := keep T .low o.low 0,
    reg := keep T .reg o.reg none, vvvv := keep T .vvvv o.vvvv none, rm := keep T .rm o.rm none,
    length := keep T .length o.length none, rounding := keep T .rounding o.rounding none,
    mask := keep T .mask o.mask none, w := keep T .w o.w false, lock := keep T .lock o.lock false,
    noTrack := keep T .noTrack o.noTrack false, zeroing := keep T .zeroing o.zeroing false,
    broadcast := keep T .broadcast o.broadcast false, nd := keep T .nd o.nd false,
    recorded := keep T .recorded o.recorded none, imm := [], needs := [] }

def lows (T : Slots) : List Nat :=
  if T.contains .low16 then List.range 16 else if T.contains .low8 then List.range 8
  else if T.contains .low2 then [0, 1] else if T.contains .odd then [1] else [0]

def align (T : Slots) : Nat :=
  if T.contains .low16 then 16 else if T.contains .low8 then 8 else if T.contains .low then 2 else 1

def implies (T : Slots) (s : Slot) (rest : Slots) : Bool := !T.contains s || rest.all T.contains

def wellFormed (T : Slots) : Bool :=
  implies T .size [.w] && implies T .memory [.operand, .seg, .addr] &&
    implies T .operand [.rm, .modrm] && implies T .broadcast [.memory] &&
    implies T .notReg [.memory] && implies T .vsib [.memory] && implies T .loose [.operand] &&
    implies T .static [.rounding] && implies T .immFirst [.imm] &&
    [.low2, .even, .odd, .low8, .low16].all (implies T · [.low])

def RmField.bare (x : RmField) : Bool := !x.isRegister && !x.isMemory

def Need.legacy : Need → Bool
  | .encoding .legacy | .mmx => true
  | _ => false

def Need.never : Need → Bool
  | .impossible => true
  | _ => false

def stable : When → Bool
  | .mandatory _ | .noRep | .lengthIn _ | .hasUnless512 _ | .intel => false
  | _ => true

/-- The need does not depend on byte 66 or rounding control, unless marked, nor ask for Intel. -/
def Need.steady (T : Slots) : Need → Bool
  | .holds c => stable c
  | .fails c => stable c && T.contains .fails
  | .either c e => stable c && stable e
  | .notMmx => T.contains .split
  | _ => true

def isStatic : Rounding → Bool
  | .static _ => true
  | _ => false

/-- What the marks say of operands that can be written. -/
def marked (T : Slots) (o : Operands) : Bool :=
  (lows T).contains o.low && T.contains .operand == o.rm.any (!·.bare) &&
    (T.contains .memory || !o.rm.any (·.isMemory)) &&
    (!T.contains .notReg || o.rm.any (·.isMemory)) &&
    (T.contains .vsib || o.rm.all (·.vectorIndex.isNone)) &&
    (T.contains .static || !o.rounding.any isStatic) &&
    (!T.contains .length || o.length.isSome || o.needs.any Need.legacy) &&
    o.needs.all (Need.steady T) && !(o.size.isSome && o.w)

structure Only (T : Slots) (o : Operands) : Prop where
  formed : wellFormed T
  within : { fields T o with imm := keep T .imm o.imm [], needs := o.needs } = o
  marked : o.needs.any Need.never || marked T o

/-- One reader after another. -/
def seq (T U : Slots) : Slots :=
  T ++ if T.contains .operand then U.filter (· != .immFirst) else U

def apart (T U : Slots) : Bool := fieldSlots.all fun s => !(T.contains s && U.contains s)

def follows (T U : Slots) : Bool := apart T U && !(T.contains .immFirst && U.contains .modrm)

/-- What holds for `T` holds for `U`, in a branch with encoding `e`. -/
def widens (e : Option Encoding) (T U : Slots) : Bool :=
  wellFormed U &&
    T.all (fun s => U.contains s || s == .notReg || s == .vexOnly && e == some .vex) &&
    [.operand, .notReg, .low, .low2, .odd, .low8, .low16].all
      (fun s => T.contains s || !U.contains s) &&
    (T.contains .length || !U.contains .length || e == some .legacy) &&
    (T.contains .broadcast || !U.contains .broadcast || !T.contains .memory || e.any (· != .evex))

variable {T U : Slots} {a b : Operands}

theorem Only.blank : Only [] blank := ⟨rfl, rfl, rfl⟩

theorem in_seq {s} (n : s ≠ .immFirst) : (seq T U).contains s = (T.contains s || U.contains s) := by
  unfold seq; split <;> simp [n]

theorem seq_left {s} (n : s ≠ .immFirst) (e : T.contains s) : (seq T U).contains s := by
  rw [in_seq n, e]; rfl
theorem seq_right {s} (n : s ≠ .immFirst) (e : U.contains s) : (seq T U).contains s := by
  rw [in_seq n, e, Bool.or_true]

theorem merge_blank : a.merge blank = a := by simp [Operands.merge, blank]
theorem blank_merge : blank.merge a = a := by simp [Operands.merge, blank]
theorem merge_assoc {c} : (a.merge b).merge c = a.merge (b.merge c) := by
  simp [Operands.merge, Option.or_assoc, Bool.or_assoc, Nat.add_assoc]

theorem merge_join : (xs : List Operands) → xs.foldr Operands.merge a = (join xs).merge a
  | [] => blank_merge.symm
