













































      (!T.contains .operand || ph .start == .address && ph .modrm == .address))
      (p.phase == .address || T.contains .operand → ph = .address)) : Finds T m P o := by
      cases r : o.rm <;> simp_all [marked, Form.rm]) f c (Pos.sawModrm ⟨ph, u, i⟩) rest car
      have := keep_same.1 (congrArg (·.rm) car.same) (formed_at l.formed e)
    ((encoding e).merge o).needs.any Need.legacy := by cases h; rfl
    ((Puts.widen (U := [.modrm]) (.pure (Eq.refl b)) rfl).next (k := k) (h b)).out ok
    (by cases ph <;> exact ready) im
    (e : !T.contains .rounding && !T.contains .size && !T.contains .length)
    (h : ∀ b, marked T o → (T.contains .operand → b = !o.rm.any (·.isMemory)) → Finds T (k b) P o) :
    (h : ∀ {f} (c : Ctx f) p, Carries c T o → Reads c m p a ⟨ph p.phase, gs ++ p.used, p.imm⟩) :
    (h : ∀ {f} (c : Ctx f) p, Carries c T o → ∃ a ph, P a ∧
    (k : setsOnly o gs && ph .address == .address &&
    (k : T.contains .operand && !T.contains .memory) :
    (r : ∀ a, Twins Ts (k a) o') :
    exact h
    exact h
    Finds T (do if ← isRegister then x else y) P o :=
    Finds T (do if ← isRegister then x else y) P o :=
    Finds T (Field.byEncoding x y z) P ((encoding e).merge o) :=
    Finds T (isRegister >>= k) P o := by
    gs.contains g || !setBy o g
    obtain rfl : b = false := by simp_all [marked]
    obtain rfl : b = true := by simp_all [marked]
    Puts (.split :: T) (do if ← Field.isMmx then x else y) a ((needing .notMmx).merge o) :=
    Puts T m a o :=
    Puts U (do if ← Field.isMmx then x else y) a ((needing .mmx).merge o) :=
    Puts U (do if ← isRegister then x else y) a o :=
    Puts U (do if ← isRegister then x else y) a o :=
    Puts U (Field.byEncoding x y z) a ((encoding .evex).merge o) := encoded h k
    Puts U (Field.byEncoding x y z) a ((encoding .legacy).merge o) := encoded h k
    Puts U (Field.byEncoding x y z) a ((encoding .vex).merge o) := encoded h k
    Puts U (Field.byEncoding x y z) a ((encoding e).merge o) :=
    Reads c isRegister p (!f.rm.isMemory) p.sawModrm := by
    Reads c m p a ⟨ph, gs ++ p.used, p.imm⟩ ∧
    Reads.isMmx.bind (.yes g r)) (fit_right k)⟩
    Reads.isMmx.to (Bool.not_eq_true' _ ▸ k.needs _ (.head _))).bind h rfl
    Steps ([.modrm] :: Ts) (isRegister >>= k) a o := by
    Steps (T :: Ts) (m >>= k) b (o.merge o') :=
    Steps (T :: Ts) (m >>= k) b o := blank_merge (a := o) ▸ h.next r
    Steps [] (pure a) b ((require ok).merge blank) := by
    Twin U (do if ← isRegister then x else y) o :=
    Twin U (do if ← isRegister then x else y) o :=
    Twin U (Field.byEncoding x y z) ((encoding .evex).merge o) := encoded h k
    Twin U (Field.byEncoding x y z) ((encoding .legacy).merge o) := encoded h k
    Twin U (Field.byEncoding x y z) ((encoding .vex).merge o) := encoded h k
    Twin U (Field.byEncoding x y z) ((encoding e).merge o) :=
    Twins (T :: Ts) (m >>= k) (o.merge o') :=
    Twins (T :: Ts) (m >>= k) (o.merge o') := (Twin.same h e).next a r
  (of id [] (T := [.split]) (a := false) (o := needing .notMmx) ⟨rfl, rfl, rfl⟩ rfl fun _ _ k =>
  (seqs Ts).contains .operand && !(seqs Ts).contains .memory && fit none Ts U
  .test l (formed_at l.formed e) fun b n r => by
  .test l (formed_at l.formed e) fun b n r => by
  cases g <;> simp [Pos.uses, setBy] at u this e ⊢ <;> grind
  cases h : f.rm.isMemory
  cases ok
  chain Ts && widens e (seqs Ts) U
  exact ⟨(x true).only, .test (x true).only rfl fun b _ _ => (x b).finds⟩
  exact ⟨a, q, pa, (Reads.isRegister (car.modrm e)).bind ra, by cases ph <;> exact ⟨s.1, s.2, s.3⟩⟩
  h.need fun _ _ _ _ _ g r => Reads.head.bind (by cases eq_of_beq g; exact r)
  have := k.2 g
  have e : T.contains .operand := formed_at l.formed (formed_at (r := .memory) l.formed k)
  have e := (Bool.and_eq_true_iff.1 k).1
  have n := granted l car.needs
  have x := fun b => blank_merge (a := o) ▸
  head.bind (head.bind pure)
  intro f c p rest car _ i
  intro f c ⟨ph, u, i⟩ rest car ready im
  let h := h.out (fit_left k)
  let h := h.out (fit_left k)
  let h := h.out (fit_left k)
  let h := h.out (fit_left k); ⟨h.only.widen (fit_right k) nofun, h.finds.widen (fit_right k)⟩
  let h := h.out (fit_left k); ⟨h.only.widen (fit_right k) nofun, h.finds.widen (fit_right k)⟩
  let ⟨e, k⟩ := Bool.and_eq_true_iff.1 k
  let ⟨e, k⟩ := Bool.and_eq_true_iff.1 k
  let ⟨e, k⟩ := Bool.and_eq_true_iff.1 k
  let ⟨e, k⟩ := Bool.and_eq_true_iff.1 k
  o.imm.isEmpty && [.lock, .vvvv, .v4, .aaa, .z, .evexB, .nd].all fun g =>
  obtain ⟨a, ph, pa, r, e⟩ := h c p car
  obtain ⟨a, q, pa, ra, s⟩ := h (!f.rm.isMemory) n (fun e => by
  out : chain Ts → Puts (seqs Ts) m a o
  out : chain Ts → Twin (seqs Ts) m o
  refine (map (modrm e)).to ?_
  refine ⟨a, _, pa, r, by simpa [k.1] using i, fun g u => ?_, e⟩
  refine ⟨fun ok => ?_⟩
  simp only [setsOnly, Bool.and_eq_true, List.isEmpty_iff, List.all_eq_true] at k
  to ⟨fun ok => let h := h.out ok; ⟨h.only, h.finds.ifMem h.only e⟩⟩ k
  to ⟨fun ok => let h := h.out ok; ⟨h.only, h.finds.ifMem h.only e⟩⟩ k
  to ⟨fun ok => let h := h.out ok; ⟨h.only, h.finds.ifReg h.only e⟩⟩ k
  to ⟨fun ok => let h := h.out ok; ⟨h.only, h.finds.ifReg h.only e⟩⟩ k
  | .evex => z
  | .legacy => x
  | .vex => y
  | [] => true
  | T :: Ts => apart T (seqs Ts) && chain Ts
  · exact ⟨fun _ => .impossible rfl⟩
  · exact ⟨fun _ => .pure (e rfl)⟩
  · simp [c.notMem h]
  · simp [c.notReg h]
  ⟨(h.only.need rfl).widen (fit_right k) fun _ => rfl, .widen (h.finds.need fun _ _ _ _ _ g r =>
  ⟨(h.only.need rfl).widen (fit_right k) legacy_need, h.finds.encoded.widen (fit_right k)⟩
  ⟨(h.only.need rfl).widen (fit_right k) legacy_need, h.finds.encoded.widen (fit_right k)⟩
  ⟨fun k => let ⟨k, k'⟩ := Bool.and_eq_true_iff.1 k; h.bind (fun a => (r a).out k') a k⟩
  ⟨fun k => let ⟨k, k'⟩ := Bool.and_eq_true_iff.1 k; h.bind (r.out k') k⟩
  ⟨l, .of gs (by simp_all) fun c p car => ⟨a, _, rfl, h c p car, by cases p.phase <;> grind⟩⟩
-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-! Rules for readers that choose between branches. -/
/-- A reader that uses neither rounding control nor byte 66. -/
/-- Readers in a row, if their fields differ. -/
/-- The operands set only these head fields and hold no constant. -/
@[expose] public section
def afterModrm (ph : Phase) : Phase := if ph = .address then .address else .modrm
def chain : List Slots → Bool
def encoded (x y z : α) : Encoding → α
def fit (e : Option Encoding) (Ts : List Slots) (U : Slots) : Bool :=
def fitMem (Ts : List Slots) (U : Slots) : Bool := (seqs Ts).contains .notReg && fit none Ts U
def fitReg (Ts : List Slots) (U : Slots) : Bool :=
def seqs (Ts : List Slots) : Slots := Ts.foldr seq []
def setsOnly (o : Operands) (gs : List PrefixField) : Bool :=
end Steps
end Twins
end X86.Encode
module
namespace Steps
namespace Twins
namespace X86.Encode
open Insn Decode DecodeM
public import X86.Proofs.Encode.Reads
structure Steps (Ts : List Slots) (m : DecodeM α) (a : α) (o : Operands) : Prop where
structure Twins (Ts : List Slots) (m : DecodeM α) (o : Operands) : Prop where
theorem encoded {e} (h : Steps Ts (encoded x y z e) a o) (k : fit (some e) Ts U) :
theorem encoded {e} (h : Twins Ts (encoded x y z e) o) (k : fit (some e) Ts U) :
theorem evex (h : Steps Ts z a o) (k : fit (some .evex) Ts U) :
theorem evex (h : Twins Ts z o) (k : fit (some .evex) Ts U) :
theorem Finds.encoded {P e} (h : Finds T (encoded x y z e) P o) :
theorem Finds.ifMem {P} (h : Finds T y P o) (l : Only T o) (k : T.contains .notReg) :
theorem Finds.ifReg {P} (h : Finds T x P o) (l : Only T o)
theorem Finds.of {P} (gs) (k : setsOnly o gs)
theorem Finds.test {k : Bool → DecodeM α} {P} (l : Only T o) (e : T.contains .modrm)
theorem fit_left {e} (k : fit e Ts U) : chain Ts := (Bool.and_eq_true_iff.1 k).1
theorem fit_right {e} (k : fit e Ts U) : widens e (seqs Ts) U := (Bool.and_eq_true_iff.1 k).2
theorem ifMem (h : Steps Ts y a o) (k : fitMem Ts U) :
theorem ifMem (h : Twins Ts y o) (k : fitMem Ts U) :
theorem ifReg (h : Steps Ts x a o) (k : fitReg Ts U) :
theorem ifReg (h : Twins Ts x o) (k : fitReg Ts U) :
theorem legacy (h : Steps Ts x a o) (k : fit (some .legacy) Ts U) :
theorem legacy (h : Twins Ts x o) (k : fit (some .legacy) Ts U) :
theorem legacy_need {e} (h : some e = some .legacy) :
theorem mmx (h : Steps Ts x a o) (k : fit (some .legacy) Ts U) :
theorem Puts.next {k : α → DecodeM β} {b} (h : Puts T m a o) (r : Steps Ts (k a) b o') :
theorem Puts.notMmx (h : Puts T y a o) :
theorem Puts.of (ph : Phase → Phase) (gs) (l : Only T o)
theorem Puts.one (h : Puts T m a o) : Steps [T] m a o := ⟨fun _ => seq_nil ▸ h⟩
theorem Puts.over {k : α → DecodeM β} {b} (h : Puts T m a blank) (r : Steps Ts (k a) b o) :
theorem Puts.still {k : α → DecodeM β} (h : Puts T m a o)
theorem Reads.isMmx {f} {c : Ctx f} {p} : Reads c Field.isMmx p (isMmx c.h) p :=
theorem Reads.isRegister {f} {c : Ctx f} {p} (e : f.rm.bare = false) :
theorem seq_nil : seqs [T] = T := by simp [seqs, seq]
theorem Steps.done : Steps [] (pure a) a blank := ⟨fun _ => .pure rfl⟩
theorem Steps.doneIf {b ok} (e : ok = true → a = b) :
theorem Steps.peek {k : Bool → DecodeM α} (h : ∀ b, Steps Ts (k b) a o) :
theorem to (h : Steps Ts m a o) (k : fit none Ts U) : Puts U m a o :=
theorem to (h : Twins Ts m o) (k : fit none Ts U) : Twin U m o :=
theorem Twin.next {k : α → DecodeM β} (h : Twin T m o) (a : α) (r : ∀ a, Twins Ts (k a) o') :
theorem Twin.one (h : Twin T m o) : Twins [T] m o := ⟨fun _ => seq_nil ▸ h⟩
theorem Twins.done : Twins [] (pure a) blank := ⟨fun _ => .pure⟩
theorem vex (h : Steps Ts y a o) (k : fit (some .vex) Ts U) :
theorem vex (h : Twins Ts y o) (k : fit (some .vex) Ts U) :
variable {T U : Slots} {Ts : List Slots} {m x y z : DecodeM α} {a : α} {o o' : Operands}
variable {α β : Type}
