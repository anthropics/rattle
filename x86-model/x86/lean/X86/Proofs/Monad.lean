







    (t.bind f).bind g = t.bind fun a => (f a).bind g := by
    fun m _ _ => funext fun c => funext fun r => (m c r).bind_assoc ..
  .mk' _ (fun m => funext fun c => funext fun r => (m c r).bind_done) (fun _ _ => rfl)
  .mk' _ Prog.bind_done (fun _ _ => rfl) Prog.bind_assoc
  induction t with
  induction t with
  | _ => rfl
  | _ => rfl
  | ask q k ih => exact congrArg (ask q) (funext ih)
  | ask q k ih => exact congrArg (ask q) (funext ih)
-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-! `Prog` and `Sem` obey the monad laws. -/
@[expose] public section
end X86
instance : LawfulMonad Prog :=
instance : LawfulMonad Sem :=
module
namespace X86
public import X86.Sem.Sem
theorem Prog.bind_assoc (t : Prog α) (f : α → Prog β) (g : β → Prog γ) :
theorem Prog.bind_done (t : Prog α) : t.bind .ret = t := by
variable {α β γ : Type}
