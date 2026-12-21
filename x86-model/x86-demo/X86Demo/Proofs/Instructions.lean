-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
module

public import X86Demo.ProofInfra.Proofs.Holds
public import X86Demo.ProofInfra.Proofs.Insn
public import X86Demo.ProofInfra.Proofs.Linear

/-! Rules for the instructions that `X86Demo.ProofInfra.Proofs.Insn` lacks. -/

@[expose] public section
namespace X86.User.WpEnv
open Insn
variable {s : WpEnv} {a : IntRegs} {x : InstrState} {r : Regs} {g src : Gpr}

/-! ## Registers -/

/-- The instruction sets `g` to `value` of the registers, and may change the flags. -/
def Sets (i : Instr) (g : Gpr) (value : Table Gpr U64 → U64) : Prop :=
  ∀ (s : WpEnv) a x Q,
    (∀ f, Q { a.set g (value a.gpr) with flags := f } x.mem) → s.Computes i a x Q

theorem Runs.undefine {u n operands flags Q} (k : ∀ f, Q () { r with flags := f } x) :
    s.Runs (Sem.undefine u (n := n) operands flags) r x Q := by
  refine .bind ⟨trivial, fun free _ => ?_⟩
  cases free
  · refine .bind (.done rfl (.bind (.done rfl ?_)))
    generalize Flags.ofBits _ = own
    induction flags generalizing r with
    | nil => exact k _
    | cons _ _ ih => exact ih (r := { r with flags := _ }) k
  · show s.Runs (Sem.forM _ flags) r x Q
    induction flags generalizing r with
    | nil => exact k _
    | cons _ _ ih => exact ⟨trivial, fun _ _ => ih (r := { r with flags := _ }) k⟩

theorem Sets.movImm {v} : Sets (.move (.mov .b64 (.reg (.low g) (.imm v)))) g fun _ => v := by
  rintro _ _ _ _ k r _ rfl
  exact ⟨rfl, _, rfl, k _⟩

theorem Sets.mov : Sets (movReg g src) g (·.get src) :=
  fun _ _ _ _ k => .movReg (k _)

theorem Sets.neg :
    Sets (.arithmetic (.unary .neg .b64 (.inPlace (.reg (.low g))) .set)) g (-·.get g) := by
  rintro _ _ _ _ k r _ rfl
  exact ⟨rfl, _, rfl, k _⟩

theorem Sets.not : Sets (.arithmetic (.not .b64 (.inPlace (.reg (.low g))))) g (~~~·.get g) := by
  rintro _ _ _ _ k r _ rfl
  exact ⟨rfl, _, rfl, k _⟩

theorem Sets.alu (op) : Sets (alu op .b64 g src) g fun t => op.apply (t.get g) (t.get src) := by
  rintro _ _ _ _ k r _ rfl
  cases op
  case add | sub => exact ⟨rfl, _, rfl, k _⟩
  all_goals
    refine ⟨trivial, fun free _ => ?_⟩
    cases free
    · exact ⟨rfl, _, rfl, k _⟩
    · exact ⟨trivial, fun _ _ => ⟨rfl, _, rfl, k _⟩⟩

theorem low_product (a b : U64) : Bits.slice (Sign.product .signed a b) 0 64 = a * b := by
  simp only [Bits.slice, Sign.product, Sign.extend, Bits.sext, Bits.zext, BitVec.ushiftRight_zero]
  rw [BitVec.setWidth_mul _ _ (by omega)]
  congr 1 <;> (ext i hi; simp [BitVec.getLsbD_signExtend, hi]; omega)

theorem Sets.imul : Sets (.arithmetic (.imul .b64 (.inPlace g) (.reg (.low src)) .set)) g
    fun t => t.get g * t.get src := by
  rintro _ _ _ _ k r _ rfl
  refine .bind (.done rfl ?_)
  refine .bind (.done rfl (.bind (.done rfl (.bind (.bind (.bind (.done rfl
    (.undefine fun _ => ?_))))))))
  simp only [← low_product] at k
  exact ⟨rfl, _, rfl, k _⟩

theorem Computes.divTen {n Q} (small : n < 2 ^ 64) (rax : a.gpr.get .rax = .ofNat 64 n)
    (rdx : a.gpr.get .rdx = 0#64) (rcx : a.gpr.get .rcx = 10#64)
    (k : ∀ f, Q { (a.set .rax (.ofNat 64 (n / 10))).set .rdx (.ofNat 64 (n % 10)) with flags := f }
      x.mem) :
    s.Computes (.arithmetic (.div .unsigned .b64 (.reg (.low .rcx)) .set)) a x Q := by
  rintro r _ rfl
  refine .bind (.done rfl ?_)
  have wide : Bits.zext 129 (r.gpr.get .rdx ++ r.gpr.get .rax) = BitVec.ofNat 129 n := by
    rw [show r.gpr.get .rdx = _ from rdx, show r.gpr.get .rax = _ from rax]
    refine BitVec.eq_of_toNat_eq ?_
    rw [Bits.zext, BitVec.toNat_setWidth, BitVec.toNat_append]
    simp
    omega
  have ten : Bits.zext 129 (r.gpr.get .rcx) = 10#129 := congrArg _ rcx
  have quotient : Bits.zext 64 (.ofNat 129 n / 10#129) = .ofNat 64 (n / 10) :=
    BitVec.eq_of_toNat_eq (by simp [Bits.zext]; omega)
  have remainder : Bits.zext 64 (.ofNat 129 n % 10#129) = .ofNat 64 (n % 10) :=
    BitVec.eq_of_toNat_eq (by simp [Bits.zext]; omega)
  have fits : Sign.overflows .unsigned 64 (.ofNat 129 n / 10#129) = false :=
    bne_eq_false_iff_eq.2 (BitVec.eq_of_toNat_eq (by simp [Sign.extend, Bits.zext]; omega))
  rw [← quotient, ← remainder, ← wide, ← ten] at k
  rw [← wide, ← ten] at fits
  have ok := Bool.or_eq_false_iff.2 ⟨congrArg (·.toNat == 0) rcx, fits⟩
  exact .bind (.done rfl (.bind (.done rfl (.bind (.done rfl (.bind (.done (when_false ok)
    (.bind (.done rfl (.bind (.done rfl (.undefine fun _ => ⟨rfl, _, rfl, k _⟩))))))))))))

/-! ## The stack -/
