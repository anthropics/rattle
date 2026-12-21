










      Q { a with flags := f } x.mem) :
    (k : Q () { r with rip := target } x) : s.Runs (X86.Sem.jump target) r x Q :=
    (k : ∀ f, f.zf = (a.gpr.get g == 0#64) → f.sf = (a.gpr.get g).msb → f.of = false →
    (skipped : cond.holds a.flags = false → Q a x.mem) :
    (taken : cond.holds a.flags = true → Q { a with rip := a.rip + offset } x.mem)
    exact .jump (target := r.rip + offset) o low ⟨rfl, _, rfl, taken yes⟩
    refine .bind (.done rfl (.bind (.done rfl ?_)))
    s.Computes (.branch (.jcc cond .b64 offset)) a x Q := by
    s.Computes (User.movReg g src) a x Q := by
    s.Computes (User.testSelf g) a x Q := by
  .arithmetic (.alu op size (.inPlace (.reg (.low g) (.reg (.low src)))) .set)
  .bind (.bind (.done (o.linearCode (canonical_low low)) ⟨trivial, k⟩))
  cases free
  exact ⟨rfl, _, rfl, k⟩
  refine .bind (.done rfl (.bind (.done rfl (.when (fun yes => ?_) fun no => ?_))))
  refine .bind (.done rfl ?_)
  refine ⟨trivial, fun free _ => ?_⟩
  rintro r _ rfl
  rintro r _ rfl
  rintro r o rfl
  rw [← BitVec.and_self (x := Table.get _ g)] at k
  · exact ⟨rfl, _, rfl, k _ rfl rfl rfl⟩
  · exact ⟨rfl, _, rfl, skipped no⟩
  · exact ⟨trivial, fun _ _ => ⟨rfl, _, rfl, k _ rfl rfl rfl⟩⟩
  · rw [o.long]
-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-! Rules for some register and jump instructions. -/
@[expose] public section
def alu (op : AluOp) (size : Size) (g src : Gpr) : Instr :=
def movReg (g src : Gpr) : Instr := .move (.mov .b64 (.reg (.low g) (.reg (.low src))))
def testSelf (g : Gpr) : Instr := .arithmetic (.test .b64 (.reg (.low g)) (.reg (.low g)))
end WpEnv
end X86.User
module
namespace WpEnv
namespace X86.User
open Insn
public import X86Demo.ProofInfra.Proofs.Cycle
public import X86User.Proofs.Tactic
theorem Computes.jcc {cond offset} (low : (a.rip + offset).toNat < 2 ^ 47)
theorem Computes.movReg {g src} (k : Q (a.set g (a.gpr.get src)) x.mem) :
theorem Computes.testSelf {g}
theorem Runs.jump {r target Q} (o : Ordinary s.config r) (low : target.toNat < 2 ^ 47)
variable {s : WpEnv} {a : IntRegs} {x : InstrState} {Q : IntRegs → Contents → Prop}
