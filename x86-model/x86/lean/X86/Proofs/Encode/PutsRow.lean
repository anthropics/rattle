-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
module

public import X86.Proofs.Encode.PutsVector

/-! Ends of lines that read in their own way. -/

@[expose] public section
namespace X86.Encode
open Insn Decode DecodeM
open Field
variable {α : Type} {U : Slots} {o : Operands} {m : DecodeM α} {a : α}

/-- Checks that pass, and read at most ModRM, change nothing. -/
theorem Finds.before {m' P} (h : Finds U m P o) (k : ∀ f (c : Ctx f) p, Carries c U o →
    ∃ q, (q = p ∨ q = p.sawModrm) ∧
      run m' (c.state p) (c.bytes p) = run m (c.state q) (c.bytes q)) :
    Finds U m' P o := by
  intro f c p rest car r i
  obtain ⟨_, rfl | rfl, e⟩ := k f c p car
  · exact let ⟨a, q, x, y, z⟩ := h f c _ rest car r i; ⟨a, q, x, e.trans y, z⟩
  · obtain ⟨ph, u, xs⟩ := p
    obtain ⟨a, q, x, y, z⟩ := h f c (Pos.sawModrm ⟨ph, u, xs⟩) rest car (by cases ph <;> exact r) i
    exact ⟨a, q, x, e.trans y, by cases ph <;> exact ⟨z.1, z.2, z.3⟩⟩

theorem Finds.noRounding {P} (h : Finds U m P o) (l : Only U o) :
    Finds U (do DecodeM.require (!(← hasEmbeddedRounding)); m) P ((needing .noRounding).merge o) :=
  Puts.noRounding.finds.bind (fun _ e => e ▸ h) Puts.noRounding.only l rfl

theorem Finds.anyLength {P} (h : Finds U m P o) (l : Only U o) :
    Finds U (DecodeM.length >>= fun _ => m) P o :=
  blank_merge (a := o) ▸ Finds.bind (T := []) (P := fun _ => True) (.of [] rfl fun _ _ _ =>
    ⟨_, _, trivial, Reads.lengthCode.map, afterLength_keeps⟩) (fun _ _ => h) .blank l rfl

def scalarOperands (last : DecodeM α) : DecodeM (MaskOperands α) := do
  pure ⟨.v128, ← Field.mergeMask, ← Field.maskReg, ← Field.vvvvVec, ← last⟩

theorem Finds.scalarCompare {β} {last : DecodeM β} {k : _ → _ → _ → β → DecodeM α} {P}
    (h : Finds U (scalarOperands last >>= fun v => k v.mask v.dst v.left v.right) P o)
    (l : Only U o) :
    Finds U (Field.maskOperands last >>= fun v => k v.mask v.dst v.left v.right) P o :=
  (h.anyLength l).before fun _ _ _ _ => ⟨_, .inl rfl, by
    simp only [Field.maskOperands, scalarOperands, run_bind, run_pure, Option.bind_assoc,
      Option.bind_some]⟩

theorem Carries.modrmByte {f} {c : Ctx f} {T} (car : Carries c T o) (k : T.contains .rm)
    (e : o.rm = some (.reg (.plain 0))) : c.m.field 6 2 = 3 ∧ c.m.field 0 3 = 0 := by
  have : f.operands.rm = o.rm := by
    simpa only [fields, keep, k, if_true] using congrArg (·.rm) car.same
  have : f.rm = .reg (.plain 0) := by rw [Form.rm, this, e]; rfl
  have k := c.notMem (by rw [this]; rfl)
  exact ⟨k.1, by rw [k.2.1, this]; rfl⟩

namespace Puts.Row

theorem bfloat16 (h : Puts U m a o) :
    Puts U (do DecodeM.require (!(← hasEmbeddedRounding)); m) a ((needing .noRounding).merge o) :=
  ⟨h.only.need rfl, h.finds.noRounding h.only⟩

theorem _root_.X86.Encode.Twin.Row.bfloat16 (h : Twin U m o) :
    Twin U (do DecodeM.require (!(← hasEmbeddedRounding)); m) ((needing .noRounding).merge o) :=
  ⟨h.only.need rfl, h.finds.noRounding h.only⟩

theorem jmpabs (h : Puts U m a o) (k : apart [.addr] U) :
    Puts (seq [.addr] U) (do DecodeM.require (!(← head).prefix67); m) a o := by
  have b : Puts [.addr] (Pure.pure ()) () blank := (Puts.pure rfl).widen rfl
  have x := b.skip (k := fun _ => m) h k
  refine ⟨x.only, x.finds.before fun f c p car => ⟨_, .inl rfl, ?_⟩⟩
  have : f.operands.addressSize = none :=
    congrArg (·.addressSize) (Carries.split (by rwa [blank_merge]) b.only h.only k).1.same
  rw [run_bind, run_head]
  simp only [Ctx.stateWith, Form.head, this]; rfl

theorem ptwrite {k : Size32Up → DecodeM α} {s} (h : Puts U (k s) a o) (e : apart sizeSlots U) :
    Puts (seq sizeSlots U) (do DecodeM.require (!(← head).prefix66); DecodeM.opSize32or64 >>= k) a
      ((Encode.opSize32or64 s).merge o) := by
  have b : Puts sizeSlots _ s _ := Puts.opSize32or64.widen rfl
  refine ⟨(b.bind h e).only, (b.bind h e).finds.before fun f c p car => ⟨_, .inl rfl, ?_⟩⟩
  have car := (car.split b.only h.only e).1
  have : f.operands.size = none := (congrArg (·.size) car.same).trans (by cases s <;> rfl)
  have : (c.state p).head.prefix66 = false := by
    have := car.size rfl
    simp_all [Ctx.stateWith, Form.head, plainSize]
  rw [run_bind, run_head, Option.bind_some, this]; rfl

theorem tilezero (h : Puts U m a o) (k : apart inRmSlots U) :
    Puts (seq inRmSlots U) (do DecodeM.require ((← modrm).field 0 3 == 0); m) a
      (anyRegister.merge o) := by
  have b := skipOperand_register.bind (k := fun _ => m) h k
  refine ⟨b.only, b.finds.before fun f c p car => ⟨_, .inr rfl, ?_⟩⟩
  have := car.modrmByte rfl rfl
  have x := fun p => Reads.modrm (c := c) (p := p) (car.modrm rfl)
  simp only [skipOperand, regOrMem, isRegister, run_bind, show ∀ p, run _ _ _ = _ from x, this,
    Option.bind_some, run_pure]
  obtain ⟨ph, _⟩ := p
  cases ph <;> rfl

theorem hreset (h : Puts U m a o) (k : apart (.reg :: inRmSlots) U) :
