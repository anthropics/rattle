-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
module

public import X86.Encode.GeneralField
public import X86.Encode.SimdField
public import X86.Encode.SystemField
public import X86.Proofs.Encode.Yields

/-! Single fields that can be written. -/

@[expose] public section
namespace X86.Encode
open Insn Decode
variable {sz : Size} {w : Seen} {T U : Slots}
variable {o : Operands} {n : Nat} {r : RegField} {l : Bool} {s : Size16Up}

def byteSlots : Slots := [.size, .w, .low, .low2]
def opcodeSlots : Slots := [.rm, .low, .low8]
def roundSlots : Slots := [.rounding, .static, .modrm]

abbrev OnRegister (w : Seen) : Prop := w.m.field 6 2 = 3
abbrev Rounds (w : Seen) : Prop := w.h.evexB ∧ OnRegister w

theorem the {α} {a : α} {P : α → Prop} (k : P a) : ∀ x, some a = some x → P x
  | _, rfl => k

theorem joined (m : Byte) (lo) {r} (t : r % 8 = 0 ∧ r < 32) : Within (m.field lo 3 + r) r := by
  simp only [Within, bit3, bit4, field_eq]; omega

theorem low_bits (m : Byte) {r} (t : r % 8 = 0 ∧ r < 32) : (m.field 0 3 + r) % 8 = m.field 0 3 ∧
    (m.field 0 3 + r) % 16 % 8 = m.field 0 3 := by have := field_lt m 0; omega

theorem evex_of (e : w.h.aaa ≠ 0#3 ∨ w.h.z ∨ w.h.evexB) : w.h.encoding = .evex :=
  Decidable.byContradiction fun n => by simp [evexOnly n] at e

namespace RmOk

theorem reg (f : r.fits w.d w.h) (b : Within (RmField.reg r).baseNumber w.h.b)
    (x : Within (RmField.reg r).indexNumber (w.h.x + w.h.x4))
    (k : l = false → OnRegister w ∧ r.number % 8 = w.m.field 0 3) : RmOk w l s (.reg r) 0 :=
  ⟨f, b, x, nofun, ⟨_, rfl, Nat.le_refl _⟩, fun e _ => beq_of_eq (k e).1,
    fun e _ => ⟨_, rfl, Nat.le_refl _, (k e).1.symm, (k e).2⟩⟩

theorem small (lt : n < 8) (k : l = false → OnRegister w ∧ n = w.m.field 0 3) :
    RmOk w l s (.reg (.plain n)) 0 :=
  reg rfl (within_low lt _) (within_low (Nat.succ_pos 7) _)
    fun e => ⟨(k e).1, (Nat.mod_eq_of_lt lt).trans (k e).2⟩

theorem register {g : Reg sz} (f : (register g).fits w.d w.h)
    (e : (register g).number = w.m.field 0 3 + w.h.b) (k : l = false → OnRegister w) :
    RmOk w l s (.reg (register g)) 0 := by
  have : (RmField.reg (Encode.register g)).baseNumber = (Encode.register g).number ∧
      (RmField.reg (Encode.register g)).indexNumber = 0 := by
    cases g <;> simp only [Encode.register] <;> (repeat' split) <;> exact ⟨rfl, rfl⟩
  exact reg f (this.1 ▸ e ▸ joined _ _ w.parsed.tidy.b) (this.2 ▸ within_low (Nat.succ_pos 7) _)
    fun c => ⟨k c, e ▸ (low_bits _ w.parsed.tidy.b).1⟩

theorem vec (k : OnRegister w) : RmOk w l s (.reg (.vec (Bits.ofNat 5
    ((w.m.field 0 3 + w.h.b) % 16 + if w.h.encoding == .evex then 2 * w.h.x else 0)).toNat)) 0 := by
  have := w.parsed.tidy.x; have := w.parsed.tidy.x4; have := w.parsed.tidy.b
  have := field_lt w.m 0
  refine reg ?_ ?_ ?_ fun _ => ⟨k, ?_⟩ <;> cases b : w.h.encoding <;>
    simp [RegField.fits, RegField.number, RmField.baseNumber, RmField.indexNumber, Within, bit3,
      bit4, b] <;> omega

theorem anyRsp (k : OnRegister w) (e : 4 = w.m.field 0 3 + w.h.b) (v : w.h.encoding = .evex)
    (x : w.h.x ≠ 0) : RmOk w l s (.reg (.vec 20)) 0 := by
  have := w.parsed.tidy.x; have := w.parsed.tidy.x4; have := w.parsed.tidy.b
  refine reg (beq_of_eq v) (within_low (by decide) _) ?_ fun _ => ⟨k, ?_⟩ <;>
    simp only [RegField.number, RmField.indexNumber, Within, bit3, bit4] <;> omega

theorem opcode (f : r.fits w.d w.h) (b : Within r.number w.h.b) : RmOk w l s (.inOpcode r) 0 :=
  ⟨f, b, within_low (Nat.succ_pos 7) _, nofun, ⟨_, rfl, Nat.le_refl _⟩, nofun, nofun⟩

theorem anyMemory : RmOk w true s (.mem (.regs (some .rbx) none) 0#64 false) 0 :=
  ⟨rfl, within_low (by decide) _, within_low (by decide) _, nofun,
    by cases s <;> exact ⟨_, rfl, Nat.le_refl _⟩, nofun, nofun⟩

end RmOk

theorem RegOk.small (lt : n < 8) : RegOk w (.plain n) := ⟨rfl, within_low lt _⟩

theorem RegOk.vec (x : Within n w.h.r) :
    RegOk w (.vec (Bits.ofNat 5 (n % if w.h.rex2 then 16 else 32)).toNat) := by
  have v := w.parsed.valid
  have := w.parsed.tidy.legacy
  have : w.h.encoding ≠ .evex → w.h.rex2 = true ∨ w.h.r < 16 := by
    cases k : w.h.encoding <;> cases r : w.h.rex2 <;> simp_all [headValid, escapeValid]
  clear v
  cases a : w.h.rex2 <;> cases b : w.h.encoding <;>
    simp_all [RegOk, RegField.fits, RegField.number, Within, bit3, bit4] <;> omega

theorem VvvvOk.read : let n := if w.d.is64Bit then w.h.vvvv + w.h.v4 else (w.h.vvvv + w.h.v4) % 8
    n < 32 ∧ VvvvOk w (.vec n) := by
  have := w.parsed.tidy.vvvv; have := w.parsed.tidy.v4; have := w.parsed.vvvv
  have := w.parsed.v4; have := w.high
  cases e : w.d.is64Bit <;> cases e : w.h.encoding <;>
    simp_all [VvvvOk, RegField.fits, RegField.number, RegField.needsRex, bit4] <;> omega

theorem VvvvOk.small (x : VvvvOk w (.vec n)) : VvvvOk w (.plain (Bits.ofNat 3 n).toNat) := by
  refine ⟨rfl, ?_, fun e => ?_, fun _ => ?_, rfl⟩ <;> (try have := x.2.2.1 e) <;>
    simp only [RegField.number, bit4, BitVec.toNat_ofNat] at * <;> omega

theorem VvvvOk.index (lt : n < 16) :
    VvvvOk w (.vec ((Bits.ofNat 5 (n + w.h.v4)).toNat / 16 * 16)) := by
  have := w.parsed.tidy.v4; have := w.parsed.v4
  cases e : w.h.encoding <;>
    simp_all [VvvvOk, RegField.fits, RegField.number, RegField.needsRex, bit4] <;> omega

namespace Gives

theorem up (g : Gives w T o n) (k : widens none T U) : Gives w U o n :=
  g.widen (e := none) k nofun nofun

theorem needing {c} (g : Gives w T o n) (x : Granted w [] c) (e : marked [] (needing c)) :
    Gives w T ((needing c).merge o) n := n.zero_add ▸ (need x e).merge g rfl

theorem require {b} (e : b = true) : Gives w [] (require b) 0 := e ▸ blank

theorem size {s} (k : ((s == .b16) != (w.d.mode.codeSize == .b16)) → w.h.prefix66) :
