-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
module

public import X86.Sem.Sem

/-! `Prog` and `Sem` obey the monad laws. -/

@[expose] public section
namespace X86
variable {α β γ : Type}

theorem Prog.bind_done (t : Prog α) : t.bind .ret = t := by
  induction t with
  | ask q k ih => exact congrArg (ask q) (funext ih)
  | _ => rfl
