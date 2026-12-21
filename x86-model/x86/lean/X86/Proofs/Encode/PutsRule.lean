-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
module

public import X86.Proofs.Encode.Reads

/-! Rules for readers that choose between branches. -/

@[expose] public section
namespace X86.Encode
open Insn Decode DecodeM
variable {α β : Type}

def seqs (Ts : List Slots) : Slots := Ts.foldr seq []

def chain : List Slots → Bool
  | [] => true
  | T :: Ts => apart T (seqs Ts) && chain Ts

def fit (e : Option Encoding) (Ts : List Slots) (U : Slots) : Bool :=
  chain Ts && widens e (seqs Ts) U
def fitReg (Ts : List Slots) (U : Slots) : Bool :=
  (seqs Ts).contains .operand && !(seqs Ts).contains .memory && fit none Ts U
def fitMem (Ts : List Slots) (U : Slots) : Bool := (seqs Ts).contains .notReg && fit none Ts U

/-- Readers in a row, if their fields differ. -/
structure Steps (Ts : List Slots) (m : DecodeM α) (a : α) (o : Operands) : Prop where
  out : chain Ts → Puts (seqs Ts) m a o

structure Twins (Ts : List Slots) (m : DecodeM α) (o : Operands) : Prop where
  out : chain Ts → Twin (seqs Ts) m o

variable {T U : Slots} {Ts : List Slots} {m x y z : DecodeM α} {a : α} {o o' : Operands}

theorem Reads.isRegister {f} {c : Ctx f} {p} (e : f.rm.bare = false) :
    Reads c isRegister p (!f.rm.isMemory) p.sawModrm := by
  refine (map (modrm e)).to ?_
  cases h : f.rm.isMemory
  · simp [c.notMem h]
  · simp [c.notReg h]

theorem Reads.isMmx {f} {c : Ctx f} {p} : Reads c Field.isMmx p (isMmx c.h) p :=
  head.bind (head.bind pure)

/-- The operands set only these head fields and hold no constant. -/
def setsOnly (o : Operands) (gs : List PrefixField) : Bool :=
  o.imm.isEmpty && [.lock, .vvvv, .v4, .aaa, .z, .evexB, .nd].all fun g =>
    gs.contains g || !setBy o g

theorem Finds.of {P} (gs) (k : setsOnly o gs)
    (h : ∀ {f} (c : Ctx f) p, Carries c T o → ∃ a ph, P a ∧
    Reads c m p a ⟨ph, gs ++ p.used, p.imm⟩ ∧
      (p.phase == .address || T.contains .operand → ph = .address)) : Finds T m P o := by
  intro f c p rest car _ i
  obtain ⟨a, ph, pa, r, e⟩ := h c p car
  simp only [setsOnly, Bool.and_eq_true, List.isEmpty_iff, List.all_eq_true] at k
  refine ⟨a, _, pa, r, by simpa [k.1] using i, fun g u => ?_, e⟩
  have := k.2 g
  cases g <;> simp [Pos.uses, setBy] at u this e ⊢ <;> grind

def afterModrm (ph : Phase) : Phase := if ph = .address then .address else .modrm

theorem Puts.of (ph : Phase → Phase) (gs) (l : Only T o)
    (k : setsOnly o gs && ph .address == .address &&
      (!T.contains .operand || ph .start == .address && ph .modrm == .address))
    (h : ∀ {f} (c : Ctx f) p, Carries c T o → Reads c m p a ⟨ph p.phase, gs ++ p.used, p.imm⟩) :
    Puts T m a o :=
  ⟨l, .of gs (by simp_all) fun c p car => ⟨a, _, rfl, h c p car, by cases p.phase <;> grind⟩⟩

theorem Finds.test {k : Bool → DecodeM α} {P} (l : Only T o) (e : T.contains .modrm)
    (h : ∀ b, marked T o → (T.contains .operand → b = !o.rm.any (·.isMemory)) → Finds T (k b) P o) :
    Finds T (isRegister >>= k) P o := by
  intro f c ⟨ph, u, i⟩ rest car ready im
  have n := granted l car.needs
  obtain ⟨a, q, pa, ra, s⟩ := h (!f.rm.isMemory) n (fun e => by
      have := keep_same.1 (congrArg (·.rm) car.same) (formed_at l.formed e)
      cases r : o.rm <;> simp_all [marked, Form.rm]) f c (Pos.sawModrm ⟨ph, u, i⟩) rest car
    (by cases ph <;> exact ready) im
  exact ⟨a, q, pa, (Reads.isRegister (car.modrm e)).bind ra, by cases ph <;> exact ⟨s.1, s.2, s.3⟩⟩

theorem Finds.ifReg {P} (h : Finds T x P o) (l : Only T o)
    (k : T.contains .operand && !T.contains .memory) :
    Finds T (do if ← isRegister then x else y) P o :=
  have e := (Bool.and_eq_true_iff.1 k).1
  .test l (formed_at l.formed e) fun b n r => by
    obtain rfl : b = true := by simp_all [marked]
    exact h

theorem Finds.ifMem {P} (h : Finds T y P o) (l : Only T o) (k : T.contains .notReg) :
    Finds T (do if ← isRegister then x else y) P o :=
  have e : T.contains .operand := formed_at l.formed (formed_at (r := .memory) l.formed k)
  .test l (formed_at l.formed e) fun b n r => by
    obtain rfl : b = false := by simp_all [marked]
    exact h

def encoded (x y z : α) : Encoding → α
  | .legacy => x
  | .vex => y
  | .evex => z

theorem Finds.encoded {P e} (h : Finds T (encoded x y z e) P o) :
    Finds T (Field.byEncoding x y z) P ((encoding e).merge o) :=
  h.need fun _ _ _ _ _ g r => Reads.head.bind (by cases eq_of_beq g; exact r)

theorem legacy_need {e} (h : some e = some .legacy) :
    ((encoding e).merge o).needs.any Need.legacy := by cases h; rfl

theorem fit_left {e} (k : fit e Ts U) : chain Ts := (Bool.and_eq_true_iff.1 k).1
