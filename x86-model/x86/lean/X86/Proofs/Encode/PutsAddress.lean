

















        ltb_iff] <;>
      ((congrArg (Bits.ofNat 5) (vsib_high c rm (k.vsib rfl))).trans (BitVec.ofNat_toNat 5 n))
      ((k.mem (a := ⟨g, .regs base stride, disp, _⟩) rfl ⟨rfl, rfl, rfl⟩ rfl).bind .pure))
      ((Reads.address (by rw [rm]; rfl) found (by rw [size]; exact parses)).bind
      ((Reads.require (by rw [rmOf, (c.mem _ _ _ rm).1 (by rw [size]; nofun) rfl]; rfl)).bind
      ((Reads.require (by rw [rmOf, sib]; rfl)).bind
      (by rw [(k.memory rfl ⟨rfl, rfl, rfl⟩ rfl).1]; rfl) (congrArg (·.broadcast) k.same))))
      (by rw [show (c.state ⟨.address, u, i⟩).address = some A from found]; exact pure)
      (if f.rm.base == some .rsp || f.rm.base == some .rbp then .ss else .ds), origin, disp, c.size⟩
      (k.mem rfl ⟨rfl, rfl, rfl⟩ rfl).map)
      (Reads.consume.bind
      (Reads.consume.bind (k.mem rfl ⟨rfl, rfl, rfl⟩ rfl).map))
      (Reads.head.bind ((Reads.head.map.to seg).bind ((Reads.addressSize.to size).map.to ?_)))))))
      c.size = s ∧ f.operands.seg = some g := by
      o.rm = some (.mem a.origin a.disp sib)) (n : o.needs = (addressSize a.addressSize).needs) :
      omega
      p.sawRm := by
      RegField.number, bit4, Bits.toNat]
      rfl)).map : Puts memSlots _ () (memoryAt x))) rfl
      rw [Ctx.size, show f.operands.addressSize = none from congrArg (·.addressSize) k.same]
      simp_all [headValid, escapeValid, noEvexFields, RmField.vectorIndex, RegField.fits,
      ⟨Bool.or_eq_true_iff.2 (.inl b), (broadcasts c b).2⟩)
    (e : f.rm = .vsib base n.toNat scale disp)
    (e : o.addressSize = some a.addressSize ∧ o.seg = some a.seg ∧
    (e : o.addressSize = some s ∧ o.seg = some g ∧ o.rm = some x)
    (k : f.operands.vvvv = none ∨ f.variant.encoding ≠ .evex) :
    (k : Parses c.d { c.h with modrm := some c.m } f.variant.tuple c.size c.rest A) :
    (keep_same.1 (congrArg (·.seg) k.same) m.2.2.2.2.2.1).trans e.2.1⟩
    (n : o.needs = (addressSize s).needs) : f.rm = x ∧ f.operands.addressSize = some s ∧
    (Reads.mem (by rw [Form.rm, show f.operands.rm = some _ from congrArg (·.rm) k.same]; rfl) (by
    (size : c.size = f.operands.addressSize.getD c.d.mode.codeSize) :
    by rw [Ctx.size, a]; exact address_read (n ▸ k.needs),
    c.h.evexB = false := by
    cases (v.1.1.1.1.1.1.2 _ long).symm.trans (off k.first)
    cases h : f.variant.encoding <;>
    exact (Reads.modrm (k.modrm rfl)).bind
    exact congrArg (Vsib.mk _ _ · _ _ _)
    exact state.bind
    have b := congrArg (·.broadcast) k.same
    have enc : c.h.encoding = f.variant.encoding := rfl
    have long := List.contains_iff_mem.1 (Bool.and_eq_true_iff.1 (k.long rfl)).1
    have plain := v.1.1.1.1.1.1.1
    have seg := seg_read (c := c) seg
    k.mem rfl ⟨rfl, rfl, rfl⟩ rfl
    n.toNat % 16 + c.h.v4 = n.toNat := by
    obtain ⟨rm, -, size, seg⟩ := k.memory rfl ⟨rfl, rfl, rfl⟩ rfl
    obtain ⟨rm, size, -⟩ := k.memory rfl ⟨rfl, rfl, rfl⟩ rfl
    obtain ⟨sib, found, parses⟩ := c.vsib _ _ _ _ rm
    omega
    Pos.sawModrm, Pos.use, Pos.uses, Bool.and_comm, show (Phase.modrm == .address) = false from rfl]
    Puts (.broadcast :: memSlots) (Field.memOrBroadcast g k) (g a) (Encode.mem a) := by
    Puts (.broadcast :: memSlots) (Field.memOrBroadcast g k) (k a) (broadcast a) := by
    Reads c DecodeM.mem p a p.sawRm :=
    Reads c DecodeM.mem p ⟨c.h.seg.getD
    Reads c modrmAddress p A p.sawRm := by
    Reads.state.bind (.no (Bool.and_eq_false_iff.2 (.inl (whole_only c
    Reads.state.bind (.yes (Bool.and_eq_true_iff.2
    refine (Reads.addressSize.to size).bind ((Reads.modrm (k.modrm rfl)).bind
    refine of (fun _ => .address) [.v4] ⟨rfl, rfl, rfl⟩ rfl fun {f} c _ k => ?_
    rw [rm] at seg
    simp only [Form.valid, Bool.and_eq_true, List.all_eq_true] at v
  (Reads.mem rm (by rw [read, size]; rfl)).to (by rw [seg_read seg, read])
  addressSizeOf c.d (f.operands.addressSize.any (· != c.d.mode.codeSize))
  all_goals
  all_goals
  all_goals rfl
  by_cases a : ph = .address
  cases r : f.operands.rounding.isSome
  cases s
  cases s <;> exact of (fun _ => .address) [.evexB] ⟨rfl, rfl, rfl⟩ rfl fun c _ k =>
  cases s <;> exact of (fun _ => .address) [] ⟨rfl, rfl, rfl⟩ rfl fun _ _ k =>
  cases s <;> exact of (fun _ => .address) [] ⟨rfl, rfl, rfl⟩ rfl fun c _ k =>
  cases s <;> refine of (fun _ => .address) [] ⟨rfl, rfl, rfl⟩ rfl fun {f} c _ k => ?_
  exact (address (by rw [e]; rfl) found (size ▸ k)).bind (head.bind (head.map.bind addressSize.map))
  exact ⟨by rw [Form.rm, (keep_same.1 (congrArg (·.rm) k.same) m.2.1).trans e.2.2]; rfl, a,
  have := n.isLt
  have a := (keep_same.1 (congrArg (·.addressSize) k.same) m.2.2.2.2.2.2.1).trans e.1
  have k := fun u => k none u i
  have v := c.valid
  let ⟨rm, size, read, seg⟩ := k.memory m e n
  obtain ⟨-, A, found, rfl, base, rfl, k⟩ := c.mem _ _ _ e
  obtain ⟨_, _, _, s⟩ := a
  obtain ⟨_, _, _, s⟩ := a
  obtain ⟨_, _, _, s⟩ := a
  obtain ⟨_, _, n, _, _, s⟩ := a
  obtain ⟨g, base, stride, disp, s⟩ := a
  obtain ⟨ph, u, i⟩ := p
  rcases k with k | k
  refine (isRegister (by simp [RmField.bare, e])).bind (.bind (require (by simp [e])) ?_)
  refine consume.bind (addressSize.bind ?_)
  refine state.bind ?_
  rw [show (c.state ⟨ph, u, i⟩).address = none from if_neg a]
  rw [show f.rm.base = A.base by rw [e]; exact base.symm]
  simp only [Form.valid, Bool.and_eq_true] at v
  simp only [List.all_cons, Bool.and_eq_true] at m
  simp only [Reads, addressParser, run_ite] at k ⊢
  split <;> simp_all [run_bind, run_change, run_pure, Ctx.stateWith, Ctx.bytes, byteIf, Pos.sawRm,
  Steps.ifMem (one (of (fun _ => .address) [] ⟨rfl, rfl, rfl⟩ rfl fun {f} _ _ k =>
  · cases a
  · cases e.symm.trans (register_only (rounds c r).1)
  · exact Bool.or_eq_false_iff.2 ⟨b, r⟩
  · exact ⟨⟨rfl, rfl, rfl⟩, fun _ _ _ _ k => nomatch k.first⟩
  · have fits := v.1.1.1.2
  · have v := c.valid
  · simp only [Form.head, Form.vvvv, k, e, RmField.vectorIndex, Option.none_or, Option.getD_some,
-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-! Readers of addresses. -/
/-- The fields of a memory operand. -/
@[expose] public section
abbrev Ctx.size (c : Ctx f) : Size16Up :=
end Puts
end X86.Encode
module
namespace Puts
namespace X86.Encode
open Insn Decode DecodeM
public import X86.Proofs.Encode.PutsPrefix
theorem Carries.mem {a : Address} {sib} (k : Carries c T o) (m : memSlots.all T.contains)
theorem Carries.memory {s g x} (k : Carries c T o) (m : memSlots.all T.contains)
theorem lane {g k : Address → α} {a} :
theorem mem {a} : Puts memSlots DecodeM.mem a (Encode.mem a) := by
theorem Reads.address {A} (e : f.rm.isMemory) (found : c.found = some A)
theorem Reads.mem {origin disp sib} (e : f.rm = .mem origin disp sib)
theorem skipOperand_at {x} : Puts memSlots skipOperand () (memoryAt x) :=
theorem skipOperand_memory : Puts memSlots skipOperand () anyMemory := skipOperand_at
theorem tileAddress {a} : Puts (.long :: memSlots) Decode.tileAddress a (Encode.tileAddress a) := by
theorem vsib {a} : Puts (.vsib :: memSlots) DecodeM.vsib a (Encode.vsib a) := by
theorem vsib_high (c : Ctx f) {base} {n : Bits 5} {scale disp}
theorem whole {g k : Address → α} {a} :
theorem whole_only (c : Ctx f) (e : f.rm.isMemory) (b : f.operands.broadcast = false) :
variable {α : Type} {f : Form} {c : Ctx f} {p : Pos} {T : Slots} {o : Operands}
