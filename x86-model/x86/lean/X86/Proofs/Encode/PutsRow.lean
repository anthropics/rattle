
























            (.cmpScalarToMask (← Decode.floatPredicate) p v.mask v.dst v.left v.right))
            (.cmpScalarToMask (← Decode.floatPredicate) p v.mask v.dst v.left v.right))
          (.sm3 (.rnds2 ((← Field.imm8).slice 1 5)) (← Field.vecReg) (← Field.vvvvVec) src))
          return Instr.simdFloat
          return Instr.simdFloat
        Encode.floatScalar Encode.sae right, Encode.floatPredicate q]) := by
        Encode.floatScalar Encode.sae right, Encode.floatPredicate q]) := by
        return Instr.crypto (.pclmulqdq x (halfAt c 0) (halfAt c 4)))
        return Instr.simdFloat (.dpp p x (c.slice 4 4) (c.slice 0 4)))
        return Instr.simdMove (.insertps x (c.slice 6 2) (c.slice 4 2) (c.slice 0 4)))
      ((Encode.opSize32or64 s).merge o) := by
      ((inReg (.plain 0)).merge (anyRegister.merge o)) := by
      (.simdFloat (.cmpScalarToMask q p k dst left right))
      (anyRegister.merge o) := by
      (do let v ← Field.maskOperands (Field.floatScalar Field.sae)
      (do let v ← Field.maskOperands (Field.floatScalar Field.sae)
      (do mayRejectUnless .hresetOperand ((← modrm) == 0xC0#8); skipOperand; m) a
      (floatPredicate (v := q)).next .done).to
      (floatPredicate (v := q)).still rfl fun _ => .done).to
      (join [Encode.mergeMask k, Encode.maskReg dst, Encode.vvvvVec left,
      (join [Encode.mergeMask k, Encode.maskReg dst, Encode.vvvvVec left,
      (Puts.floatScalar (x := right) @Puts.sae rfl rfl).next .done) rfl
      (Twin.floatScalar (x := right) @Twin.sae rfl rfl).next right fun _ => .done).to rfl
      (U := .imm :: scalarSlots (.rounding :: rmSlots)) rfl
      (U := .imm :: scalarSlots (.rounding :: rmSlots)) rfl
      (vvvvVec (v := left)).still rfl fun _ =>
      left, right⟩ fun _ =>
      Option.bind_some]⟩
      run m' (c.state p) (c.bytes p) = run m (c.state q) (c.bytes q)) :
      v.slice 6 2 = a ∧ v.slice 4 2 = b ∧ v.slice 0 4 = c := by decide
    ((mergeMask (k := k)).still rfl fun _ => (@maskReg dst).still rfl fun _ =>
    (.crypto (.pclmulqdq x l r)) (join [Encode.imm8 (byte (l.index + 16 * r.index))]) := by
    (.crypto (.sm3 (.rnds2 n) dst left src))
    (.simdFloat (.dpp p x a b)) (join [Encode.imm8 (a ++ b)]) :=
    (.simdMove (.insertps x src dst zeroed)) (join [Encode.imm8 (src ++ dst ++ zeroed)]) :=
    (.system (.urdmsr dst (.imm v))) (join [Encode.narrowed 32 v]) :=
    (.system (.uwrmsr (.imm v) src)) (join [Encode.narrowed 32 v]) :=
    (by rw [(by decide : ∀ n : Bits 5, (byte (2 * n.toNat)).slice 1 5 = n)])
    (do let c ← Field.imm8
    (do let c ← Field.imm8
    (do let c ← Field.imm8
    (do return Instr.crypto
    (do return Instr.system (.urdmsr dst (.imm (Bits.zext 64 (← Field.unsigned 32)))))
    (do return Instr.system (.uwrmsr (.imm (Bits.zext 64 (← Field.unsigned 32))) src))
    (e : o.rm = some (.reg (.plain 0))) : c.m.field 6 2 = 3 ∧ c.m.field 0 3 = 0 := by
    (Field.floatScalar Field.sae)) _ :=
    (Field.floatScalar Field.sae)) _ _ :=
    (h : Finds U (scalarOperands last >>= fun v => k v.mask v.dst v.left v.right) P o)
    (join [Encode.imm8 (byte (2 * n.toNat)), Encode.vecReg dst, Encode.vvvvVec left]) :=
    (l : Only U o) :
    congrArg (·.addressSize) (Carries.split (by rwa [blank_merge]) b.only h.only k).1.same
    exact ⟨a, q, x, e.trans y, by cases ph <;> exact ⟨z.1, z.2, z.3⟩⟩
    Finds U (DecodeM.length >>= fun _ => m) P o :=
    Finds U (do DecodeM.require (!(← hasEmbeddedRounding)); m) P ((needing .noRounding).merge o) :=
    Finds U (Field.maskOperands last >>= fun v => k v.mask v.dst v.left v.right) P o :=
    Finds U m' P o := by
    have := c.m.isLt; simp only [field_eq, Bits.toNat] at *; show _ = 192; omega)
    have := car.size rfl
    obtain ⟨a, q, x, y, z⟩ := h f c (Pos.sawModrm ⟨ph, u, xs⟩) rest car (by cases ph <;> exact r) i
    Option.bind_some, run_pure]
    Pure.pure (Instr.simdFloat (.cmpScalarToMask q p v.mask v.dst v.left v.right))) <|
    Pure.pure (Instr.simdFloat (.cmpScalarToMask q p v.mask v.dst v.left v.right))) ⟨.v128, k, dst,
    Puts (.imm :: scalarSlots (.rounding :: rmSlots))
    Puts (seq (.reg :: inRmSlots) U)
    Puts (seq [.addr] U) (do DecodeM.require (!(← head).prefix67); m) a o := by
    Puts (seq inRmSlots U) (do DecodeM.require ((← modrm).field 0 3 == 0); m) a
    Puts (seq sizeSlots U) (do DecodeM.require (!(← head).prefix66); DecodeM.opSize32or64 >>= k) a
    Puts U (do DecodeM.require (!(← hasEmbeddedRounding)); m) a ((needing .noRounding).merge o) :=
    return Instr.simdFloat (.cmpScalarToMask (← Decode.floatPredicate) p a b c d)) b.only⟩
    return Instr.simdFloat (.cmpScalarToMask (← Decode.floatPredicate) p a b c d)) b.only⟩
    rw [c.digit, Form.reg, show f.operands.reg = _ from congrArg (·.reg) car.same]; rfl
    simp [Operands.merge, inReg, anyRegister, blank]] at b
    simp only [Field.maskOperands, scalarOperands, run_bind, run_pure, Option.bind_assoc,
    simp_all [Ctx.stateWith, Form.head, plainSize]
    simpa only [fields, keep, k, if_true] using congrArg (·.rm) car.same
    Steps.to (mergeMask (k := k).next <| (@maskReg dst).next <| (vvvvVec (v := left)).next <|
    Twin (.imm :: scalarSlots (.rounding :: rmSlots))
    Twin U (do DecodeM.require (!(← hasEmbeddedRounding)); m) ((needing .noRounding).merge o) :=
    ∃ q, (q = p ∨ q = p.sawModrm) ∧
    ⟨(), p, rfl, .pure, i, fun g e => by cases g <;> simpa [setBy, inReg, blank] using e, by simp⟩⟩
    ⟨_, _, trivial, Reads.lengthCode.map, afterLength_keeps⟩) (fun _ _ => h) .blank l rfl
    ⟨⟨rfl, rfl, rfl⟩, fun _ _ p _ _ _ i =>
  (h.anyLength l).before fun _ _ _ _ => ⟨_, .inl rfl, by
  (imm8.map.to (by simp only [this])).last
  (imm8.map.to (by simp only [this])).last
  (narrowed (g := fun v => Instr.system (.urdmsr dst (.imm v))) rfl).last
  (narrowed (g := fun v => Instr.system (.uwrmsr (.imm v) src)) rfl).last
  .to (Steps.to (imm8.next <| vecReg.next <| vvvvVec.next .done) rfl)
  blank_merge (a := o) ▸ Finds.bind (T := []) (P := fun _ => True) (.of [] rfl fun _ _ _ =>
  cases l <;> cases r <;> exact .last (.to (.map imm8) rfl)
  cases ph <;> rfl
  exact ⟨b.only, b.finds.scalarCompare (k := fun a b c d => do
  exact ⟨b.only, b.finds.scalarCompare (k := fun a b c d => do
  exact ⟨k.1, by rw [k.2.1, this]; rfl⟩
  have : (c.state p).head.prefix66 = false := by
  have : c.m = 0xC0#8 := BitVec.eq_of_toNat_eq (by
  have : f.operands.addressSize = none :=
  have : f.operands.rm = o.rm := by
  have : f.operands.size = none := (congrArg (·.size) car.same).trans (by cases s <;> rfl)
  have : f.rm = .reg (.plain 0) := by rw [Form.rm, this, e]; rfl
  have : ∀ (a b : Bits 2) (c : Bits 4), let v : Byte := a ++ b ++ c
  have : ∀ a b : Bits 4, let v : Byte := a ++ b; v.slice 4 4 = a ∧ v.slice 0 4 = b := by decide
  have := car.modrmByte rfl rfl
  have := car.modrmByte rfl rfl
  have b : Puts [.addr] (Pure.pure ()) () blank := (Puts.pure rfl).widen rfl
  have b : Puts sizeSlots _ s _ := Puts.opSize32or64.widen rfl
  have b := (r.bind (k := fun _ => skipOperand) skipOperand_register rfl).bind (k := fun _ => m) h k
  have b := (x.next (k := fun v => Decode.floatPredicate >>= fun q =>
  have b := (x.next (k := fun v => Decode.floatPredicate >>= fun q =>
  have b := skipOperand_register.bind (k := fun _ => m) h k
  have car := (car.split b.only h.only e).1
  have d : c.m.field 3 3 = 0 := by
  have k := c.notMem (by rw [this]; rfl)
  have r : Puts [.reg] (Pure.pure ()) () (inReg (.plain 0)) :=
  have x : Puts (scalarSlots (.rounding :: rmSlots)) (scalarOperands
  have x : Twin (scalarSlots (.rounding :: rmSlots)) (scalarOperands
  have x := b.skip (k := fun _ => m) h k
  have x := fun p => Reads.modrm (c := c) (p := p) (car.modrm rfl)
  intro f c p rest car r i
  obtain ⟨_, rfl | rfl, e⟩ := k f c p car
  obtain ⟨ph, _⟩ := p
  pure ⟨.v128, ← Field.mergeMask, ← Field.maskReg, ← Field.vvvvVec, ← last⟩
  Puts.noRounding.finds.bind (fun _ e => e ▸ h) Puts.noRounding.only l rfl
  refine ⟨(b.bind h e).only, (b.bind h e).finds.before fun f c p car => ⟨_, .inl rfl, ?_⟩⟩
  refine ⟨b.only, b.finds.before fun f c p car => ⟨_, .inr rfl, ?_⟩⟩
  refine ⟨b.only, b.finds.before fun f c p car => ⟨_, .inr rfl, ?_⟩⟩
  refine ⟨x.only, x.finds.before fun f c p car => ⟨_, .inl rfl, ?_⟩⟩
  rw [run_bind, Reads.modrm (car.modrm rfl), this]; rfl
  rw [run_bind, run_head, Option.bind_some, this]; rfl
  rw [run_bind, run_head]
  rw [show join [_, _, _, _, _] = _ from merge_join [_, _, _, _]]
  rw [show join [_, _, _, _, _] = _ from merge_join [_, _, _, _]]
  rw [show Operands.merge _ o = (inReg (.plain 0)).merge (anyRegister.merge o) by
  simp only [Ctx.stateWith, Form.head, this]; rfl
  simp only [skipOperand, regOrMem, isRegister, run_bind, show ∀ p, run _ _ _ = _ from x, this,
  · exact let ⟨a, q, x, y, z⟩ := h f c _ rest car r i; ⟨a, q, x, e.trans y, z⟩
  · obtain ⟨ph, u, xs⟩ := p
  ⟨h.only.need rfl, h.finds.noRounding h.only⟩
  ⟨h.only.need rfl, h.finds.noRounding h.only⟩
-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-! Ends of lines that read in their own way. -/
/-- Checks that pass, and read at most ModRM, change nothing. -/
@[expose] public section
def scalarOperands (last : DecodeM α) : DecodeM (MaskOperands α) := do
end Puts.Row
end X86.Encode
module
namespace Puts.Row
namespace X86.Encode
open Field
open Insn Decode DecodeM
public import X86.Proofs.Encode.PutsVector
theorem _root_.X86.Encode.Twin.Row.bfloat16 (h : Twin U m o) :
theorem _root_.X86.Encode.Twin.Row.cmpScalarToMask {q p k dst left right} :
theorem bfloat16 (h : Puts U m a o) :
theorem Carries.modrmByte {f} {c : Ctx f} {T} (car : Carries c T o) (k : T.contains .rm)
theorem cmpScalarToMask {q p k dst left right} :
theorem dpp {p x a b} : Puts immSlots
theorem Finds.anyLength {P} (h : Finds U m P o) (l : Only U o) :
theorem Finds.before {m' P} (h : Finds U m P o) (k : ∀ f (c : Ctx f) p, Carries c U o →
theorem Finds.noRounding {P} (h : Finds U m P o) (l : Only U o) :
theorem Finds.scalarCompare {β} {last : DecodeM β} {k : _ → _ → _ → β → DecodeM α} {P}
theorem hreset (h : Puts U m a o) (k : apart (.reg :: inRmSlots) U) :
theorem insertps {x src dst zeroed} : Puts immSlots
theorem jmpabs (h : Puts U m a o) (k : apart [.addr] U) :
theorem pclmulqdq {x l r} : Puts immSlots
theorem ptwrite {k : Size32Up → DecodeM α} {s} (h : Puts U (k s) a o) (e : apart sizeSlots U) :
theorem sm3 {n dst left src} : Puts (.vvvv :: regSlots ++ immSlots)
theorem tilezero (h : Puts U m a o) (k : apart inRmSlots U) :
theorem urdmsr {v dst} : Puts immSlots
theorem uwrmsr {v src} : Puts immSlots
variable {α : Type} {U : Slots} {o : Operands} {m : DecodeM α} {a : α}
