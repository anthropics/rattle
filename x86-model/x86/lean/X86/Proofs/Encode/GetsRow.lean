-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
module

public import X86.Proofs.Encode.GetsField

/-! What the irregular ends of lines yield. -/

@[expose] public section
namespace X86.Encode
open Insn Decode
variable {α β : Type} {sz : Size} {w : Seen} {T U : Slots}
variable {m : DecodeM Instr} {R : Instr → Operands → Prop}

/-- ModRM may be read after a constant that follows the operand. -/
theorem Gets.after {V} {x : DecodeM α} {y : DecodeM β} {k : α → β → DecodeM Instr} {f g}
    (a : Undoes w T x f) (b : Undoes w U y g)
    (c : ∀ u v, Gets w V (k u v) fun i o => R i ((f u).merge ((g v).merge o)))
    (ok : follows T U) (ok' : follows (seq T U) V) :
    Gets w (seq (seq T U) V) (x >>= fun u => y >>= k u) R :=
  ⟨fun p l => .bind ((a.gets.out p l.left.left).mono fun u q ⟨_, _, rfl, a1, a2, a3, a4⟩ =>
    .bind ((b.gets.out q (l.left.right a4 a1.formed ok)).mono fun v r ⟨_, _, rfl, b1, b2, b3, b4⟩ =>
      have g := Gives.merge ⟨a1, a2⟩ ⟨b1, b2⟩ ok
      ((c u v).out r (l.right (a4.trans b4) g.1.formed ok')).mono fun _ _ ⟨_, _, e, c1, c2, _, z⟩ =>
        have g := g.merge ⟨c1, c2⟩ ok'
        ⟨_, _, merge_assoc ▸ e, g.1, g.2, by omega, (a4.trans b4).trans z⟩))⟩

namespace Gets.Row

theorem checkHead {b : Head → Bool} (h : Gets w T m R) :
    Gets w T (do DecodeM.require (b (← DecodeM.head)); m) R := .head fun _ => .require fun _ => h
theorem tilezero (k : ∀ t, R (.amx (.tilezero t)) (join [anyRegister, Encode.tileReg t])) :
    Gets w (.reg :: .loose :: inRmSlots) (do
      DecodeM.require ((← DecodeM.modrm).field 0 3 == 0)
      return .amx (.tilezero (← Decode.tileReg))) R :=
  .widen (.bind (.modrm fun _ => .require fun _ => .step .tileReg (fun _ => .pure (k _)) rfl) rfl)
    rfl
theorem bfloat16 (h : Gets w T m fun i o => R i ((needing .noRounding).merge o)) :
    Gets w (.modrm :: T) (do DecodeM.require (!(← DecodeM.hasEmbeddedRounding)); m) R :=
  .noRounding fun g => .add (T := []) g h rfl
theorem amdMayIgnore {d f} : Gets w T (do DecodeM.amdMayIgnore d f; m) R :=
  ⟨fun _ _ => .bind .amdMayIgnore⟩
theorem hreset (k : R (.privileged .hreset) (join [inReg (.plain 0), anyRegister, imm8 0#8])) :
    Gets w (.reg :: .imm :: .loose :: inRmSlots) (do
      DecodeM.mayRejectUnless .hresetOperand ((← DecodeM.modrm) == 0xC0#8)
      DecodeM.skipOperand
      let _ ← Field.imm8
      return .privileged .hreset) R :=
  .checkModrm (b := (· == 0xC0#8)) (.widen (.add (.reg (.small (Nat.succ_pos 7))) (.bind
    (.skipOperand_register (.bind (.anyByte _ fun _ => .pure k) rfl)) rfl) rfl) rfl) rfl
theorem xbegin (a : ∀ v, R (.tsx (.xbegin v)) (join [opSize .b16, signedFor .b16 v]))
    (b : ∀ v, R (.tsx (.xbegin v)) (join [opSize .b32, signedFor .b32 v])) :
    Gets w (sizeSlots ++ immSlots)
      (do return .tsx (.xbegin (← Field.signedFor (← DecodeM.opSize).size))) R :=
  .widen (.bind (.twoSizes (.step .signedFor (fun _ => .pure (a _)) rfl) (.step .signedFor (fun _
    => .pure (b _)) rfl) (.step .signedFor (fun _ => .pure (b _)) rfl)) rfl) rfl
theorem pop2
    (k : ∀ a b, R (.stack (.pop2 a b)) (join [Encode.registerPair a b, Encode.require (a != b)])) :
    Gets w ([.nd, .vvvv, .loose] ++ inRmSlots) (do
