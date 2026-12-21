-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
module

public import X86User.Proofs.Tactic
public import X86Demo.ProofInfra.Proofs.Cycle

/-! Rules for some register and jump instructions. -/

@[expose] public section
namespace X86.User
open Insn
variable {s : WpEnv} {a : IntRegs} {x : InstrState} {Q : IntRegs → Contents → Prop}

def movReg (g src : Gpr) : Instr := .move (.mov .b64 (.reg (.low g) (.reg (.low src))))
def testSelf (g : Gpr) : Instr := .arithmetic (.test .b64 (.reg (.low g)) (.reg (.low g)))

def alu (op : AluOp) (size : Size) (g src : Gpr) : Instr :=
  .arithmetic (.alu op size (.inPlace (.reg (.low g) (.reg (.low src)))) .set)

namespace WpEnv

theorem Computes.movReg {g src} (k : Q (a.set g (a.gpr.get src)) x.mem) :
    s.Computes (User.movReg g src) a x Q := by
  rintro r _ rfl
  exact ⟨rfl, _, rfl, k⟩

theorem Computes.testSelf {g}
