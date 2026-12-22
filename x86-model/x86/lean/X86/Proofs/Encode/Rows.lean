



























      (.right (.entry (rows := [(_, _)]) p (by decide +kernel)))
      (Form.meets d ⟨code, ⟨.legacy, [.noRep, .rexB], .unscaled⟩, o⟩) = true := by
      (if (register r).number % 8 == 0 then [.noRep, .rexB] else []) [opSize s, opcodeReg r] := by
      (if (register r).number % 8 == 0 then [.noRep, .rexB] else []) [opSize s, opcodeReg r]) := by
      (movrs sz [opSizeOrByte sz, reg r, mem a]) (join [opSizeOrByte sz, reg r, mem a])) :
      .bind .opSize (.bind .opcodeReg (.pure rfl) rfl) rfl
      exact .extra h b rfl rfl (by simp_all [factIf])
      Form.bytes 0 d ⟨code, ⟨.legacy, [], .unscaled⟩, o⟩ := by
      movrsRead⟩ :=
      pure (.confidential .tdcall)⟩ := by
      pure (.svm .skinit)⟩ := by
    (.left (.entry (rows := [(_, _)]) p (by decide +kernel)))
    (a : Selects xchgSlots (fun _ => []) xchgRead (opRows 0x90 [.noRep, .rexB]))
    (b : (Form.head d ⟨code, ⟨.legacy, [], .unscaled⟩, o⟩).b ≠ 0) :
    (b : Selects xchgSlots (fun low => factIf (low == 0) .rexB true) xchgRead (opRows 0x90 [])) :
    (by rw [p.one.1, p.one.2]; decide +kernel)
    (by rw [p.one.1, p.one.2]; decide +kernel)
    (fun a => .pure (.low fun e => k w p sz r a ?_)) rfl) rfl) rfl) rfl
    (h ((key_parts w.parsed.tidy.map).2.2 ▸ ok.low)).out n seen only ok⟩
    (h : Done w [.fails] fs (needing x)) : Done w [] fs blank :=
    (h : ∀ d : Dialect, d.cpu.has x → fs.any fun f => (f.bytes 0 d).isSome) : Done w E fs o :=
    (h _ (w.holds _ (List.contains_iff_mem.1 (List.all_eq_true.1 k _ p.variant))))⟩
    (k : (opRows 0x0F01 cs).all (calm [.fails]))
    (k : covers xchgSlots first count us (opRows 0x90 [])) :
    (k : us.all (·.conditions.contains (.has .svm))) : Done w E (forms (.svm .vmmcall)) o :=
    (k : us.all (·.conditions.contains .memory) && !E.contains .loose)
    (List.all_eq_true.2 fun _ _ => rfl)
    (lt : (register r).number < 32) (h : Done w E (op 0x90 [] [opSize s, opcodeReg r]) o) :
    (opSizeOrByte sz).low = first % 2 → Done w (seq byteSlots (seq regSlots (seq memSlots [])))
    (p : (opRows 0x0F01 cs).all fun r => portable [.fails] r.2 i) :
    (r : o.rm.any (·.isRegister)) : Done w E fs o := by
    (s : Selects [.fails] (fun _ => factsFrom x) (pure i) (opRows 0x0F01 cs))
    .pure (.left (.withRax (e ▸ p.notRax n) ?_ (.entry p k)))) rfl) rfl)
    Bool.and_eq_true, List.all_eq_true] at v
    cases mode <;> cases all <;> rfl
    cases mode <;> cases all <;> rfl
    cases mode <;> cases all <;> rfl
    cases s <;> rfl
    cases sz <;> cases e <;> exact .right (.entry (rows := [(_, _)]) p (by decide +kernel))
    Covers forms ⟨first, 1, [u], movrsRead⟩ := by
    Covers forms ⟨first, count, us, xchgRead⟩ := by
    Done w E (exchangeWithRax s.size (.reg r) (.low .rax)) o := by
    Form.bytes 0 d ⟨code, ⟨.legacy, [.noRep, .rexB], .unscaled⟩, o⟩ =
    Good (.exchange (.xchg sz left right)) (exchangeWithRax sz left right) := by
    Good i (op 0x0F01 cs [needing x]) := by
    have h : Puts xchgSlots xchgRead _ (join [opSize s, opcodeReg r]) :=
    intro s r
    obtain ⟨_, mode, _, all⟩ := d
    obtain ⟨_, mode, _, all⟩ := d
    show ((o.rep.getD .none == .none) && (_ != 0 && true)) = true
    simp [field_eq] at *; omega
    simp [r]; exact b
    simp only [forms, svmForms, op, List.any, Form.bytes, Form.valid, List.all, Form.meets, h]
    simp_all [test]
    split
    this]
    w.h.opcode.field 0 3 + w.h.b ≠ 0 := by
    · exact .entry h a rfl rfl
    · have : (join [opSize s, opcodeReg r]).low = 0 + (register r).number % 8 := by cases s <;> rfl
    ⟨0x048B, 1, [⟨.evex, [.lengthIn [.v128], .only64, .noRep, .has .movrs], .unscaled⟩],
    ⟨0x0F01, 1, [⟨.legacy, [.mandatory .np, .modrm 0xDE, .has .svm], .unscaled⟩],
    ⟨0x0F01, 1, [⟨.legacy, [.mandatory .p66, .modrm 0xCC, .has .vmx], .unscaled⟩],
    ⟨rfl, rfl, rfl⟩ (.right (.entry (rows := [(_, _)]) p (by decide +kernel))))) rfl
  (List.range' first count).all (· % 8 != 0) || us.all (·.conditions.contains .rexB)
  .always fun d => by
  .always fun d => by
  .having p k fun ⟨_, mode, _, all⟩ h => by
  .movrs fun _ p sz _ _ e => by
  cases k : test w.d w.h w.m .intel
  cases left; rotate_left; · exact .nil
  cases right; rotate_left; · exact .nil
  cases sz
  cases x <;> first | cases n; done | cases this
  exact List.mem_singleton.1 m ▸ e
  have : (addressSize a.addressSize).low = 0 := by cases a.addressSize <;> rfl
  have : [When.noRep, .rexB].all
  have : exchangeWithRax s.size (.reg r) (.low .rax) = op 0x90
  have : upper (register r).number ≠ 0 := by simp [upper, bit3, bit4] at *; omega
  have := (key_parts w.parsed.tidy.map).2.2
  have := field_lt w.h.opcode 0; have := w.parsed.tidy.b
  have := ok.needs x m
  have := p.one.1
  have := v.1.1.1.1.1.2 _ (.head _)
  have := w.holds _ (k.1 _ p.variant)
  have e : (opSizeOrByte sz).low + (0 + (addressSize a.addressSize).low) = _ % 256 % 2 := e
  have e := w.earlier (cs := [.intel, .mandatory .p66, .modrm 0xCC, .has .hypervisor])
  have e := w.earlier (cs := [.mandatory .np, .modrm 0xDE, .has .svmLock])
  have one : ∀ (s : Size16Up) r, Good (.exchange (.xchg s.size (.reg r) (.low .rax))) (op 0x90
  have t := w.holds
  have t := w.holds
  have v := c.valid
  obtain ⟨_, -, y⟩ := ok.rm
  obtain ⟨_, m, e⟩ := h.out k seen a b c d
  obtain ⟨x, e, r⟩ := (Option.any_eq_true ..).1 r
  obtain ⟨x, m, n⟩ := List.any_eq_true.1 k
  omega
  omega
  rcases k with k | k
  refine .extra (.need (.widen (.pure rfl) rfl) a) s k p fun _ _ c => ?_
  refine .gets (fun w p => .pure (.given (x := .fails (.has .svmLock)) ⟨rfl, nofun, ?_⟩
  refine .gets (fun w p => .pure ?_) rfl
  refine .gets (fun w p => .step .opSize (fun s => .bind (Gets.Row.numbered fun r e =>
  refine .gets (fun w p => .step .opSizeOrByte (fun sz => .step .reg (fun r => .step .mem
  refine .given (x := .fails (.has .hypervisor)) ⟨rfl, nofun, ?_⟩ ⟨rfl, rfl, rfl⟩
  refine .onlyIf fun e => eq_of_beq e ▸ ?_
  refine ⟨fun _ _ _ ok => ?_⟩
  refine ⟨fun _ _ _ ok => ?_⟩
  refine ⟨fun k seen a b c d => ⟨_, .head _, ?_⟩⟩
  return .exchange (.xchg (← DecodeM.opSize).size (.reg (← Field.opcodeReg)) (.low .rax))
  return .move (.movrs (← DecodeM.opSizeOrByte) (← Field.reg) (← DecodeM.mem))
  rfl
  rw [bytes_rexB (by cases s <;> rfl) (by cases s <;> exact this)]
  rw [this]
  simp [test, (y x e).kind k.2 (by simp [RmField.bare, r]), r] at this
  simp only [Bool.and_eq_true, List.all_eq_true, List.contains_iff_mem, Bool.not_eq_true'] at k
  simp only [Encode.notRax, Bool.or_eq_true, List.all_eq_true, List.mem_range'_1] at k
  simp only [Form.bytes, Form.valid, Form.segmentFits, Form.broadcastFits, Form.roundingFits,
  simp only [Form.valid, Form.segmentFits, Form.broadcastFits, Form.roundingFits,
  simp_all [p.one.2]
  simp_all [p.one.2]
  split
  split; rotate_left; · exact h
  unfold factsFrom
  {us : List Variant}
  | .fails (.has x) => [(.has x, false)]
  | .holds .amd => [(.amd, true)]
  | _ => []
  · exact .given (x := .holds .amd) ⟨rfl, (Bool.not_eq_false' _).mp k⟩ ⟨rfl, rfl, rfl⟩
  · exact .nil
  · exact List.forall_mem_singleton.2 ((Bool.not_eq_true' _).mp this)
  · exact List.forall_mem_singleton.2 this
  · exact one .b16 _
  · exact one .b32 _
  · exact one .b64 _
  · have := k _ p.key
  · have := w.holds _ (List.contains_iff_mem.1 (k _ p.variant))
  · nofun
  ⟨by have := p.key; omega, List.mem_singleton.1 p.variant⟩
  ⟨fun _ _ _ _ _ _ => List.any_eq_true.1
  ⟨fun n seen _ ok => h.out n seen l { ok with needs := List.forall_mem_singleton.2 g }⟩
  ⟨fun n seen only ok =>
-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-! Lines whose forms depend on more than their conditions. -/
/-- The register in the opcode is not RAX. -/
/-- What the need says of the processor. -/
@[expose] public section
def factsFrom : Need → Facts
def movrsRead : DecodeM Instr := do
def notRax (first count : Nat) (us : List Variant) : Bool :=
def xchgRead : DecodeM Instr := do
def xchgSlots : Slots := seq sizeSlots (seq opcodeSlots [])
end X86.Encode
module
namespace X86.Encode
open Insn Decode
public import X86.Encode.Encoder
public import X86.Proofs.Encode.GetsBase
public import X86.Proofs.Encode.PutsOperand
public import X86.Proofs.Encode.Sound
theorem bytes_rexB {d code o} (r : o.rep = none)
theorem Covers.movrs {u} (k : ∀ w, Picks w first 1 [u] → ∀ sz (r : Reg sz) a,
theorem Covers.Row.movrsWide : Covers forms
theorem Covers.Row.skinit : Covers forms
theorem Covers.Row.tdcall : Covers forms
theorem Covers.Row.xchg (n : notRax first count us)
theorem Done.given {x} (g : Granted w [.fails] x) (l : Only [.fails] (needing x))
theorem Done.having {x} (p : Picks w first count us) (k : us.all (·.conditions.contains (.has x)))
theorem Done.low (h : o.low = w.h.opcodeKey % 256 % align E → Done w E fs o) : Done w E fs o :=
theorem Done.Row.never (k : o.needs.any Need.never) : Done w E fs o := by
theorem Done.Row.nop : Done w E (forms (.move .nop)) o :=
theorem Done.Row.notRegister (p : Picks w first count us)
theorem Done.Row.ud2 : Done w E (forms (.move .ud2)) o :=
theorem Done.Row.vmmcall (p : Picks w first count us)
theorem Done.withRax {s : Size16Up} {r : Reg s.size} (n : (register r).number ≠ 0)
theorem Good.Row.given {i cs x} (a : Need.steady [.fails] x)
theorem Good.Row.xchg {sz left right}
theorem Picks.notRax (p : Picks w first count us) (k : notRax first count us) :
theorem Picks.one {u} (p : Picks w first 1 [u]) : w.h.opcodeKey = first ∧ w.v = u :=
variable {w : Seen} {E : Slots} {o : Operands} {fs : List Form} {first count : Nat}
