













    (k : ∀ a y, P a y → Q a y) : ReqWp h space f x q Q := by
    (k : ∀ a, P a → Q a) : PlatformWp h q Q := by
    (w : s.Runs m r x fun a r y => s.Runs (g a) r y Q) : s.Runs (m >>= g) r x Q :=
    s.Runs (X86.Sem.when b m) r x Q := by
    s.Runs m r x Q :=
    s.Runs m r x Q := by
    s.Wp (t.bind g) x Q := by
    {x : InstrState}
  all_goals exact fun a => k _ (w a)
  all_goals exact fun a => k _ _ (w a)
  case any => exact fun a b => k _ _ (w a b)
  case choice => exact fun b ok => k _ _ (w b ok)
  case clock | random => exact w
  case fence | persist => exact k _ _ w
  case fetch | store => exact ⟨w.1, k _ _ w.2⟩
  case load => exact w.imp (.imp_right fun w a b => k _ _ (w a b)) fun w a => k _ _ (w a)
  case platform => exact PlatformWp.mono w fun _ => k _ _
  case readMsr => exact fun v known => k _ (w v known)
  case rmw => exact ⟨w.1, fun a b => k _ _ (w.2 a b)⟩
  case translate => exact ⟨k _ _ w.1, fun a => k _ _ (w.2.1 a), fun a b => k _ _ (w.2.2 a b)⟩
  cases b
  cases q
  cases q
  exact k
  induction t generalizing x with
  induction t generalizing x with
  rw [Runs, e]
  Wp.bind w
  Wp.bind w
  Wp.mono w fun _ => k _ _
  | ask _ _ ih => exact ⟨w.1, w.2.mono fun a _ => ih a⟩
  | ask _ _ ih => exact ⟨w.1, w.2.mono fun a _ => ih a⟩
  | exit e => cases e <;> exact w
  | exit e => cases e <;> exact w
  | ret => exact k _ _ w
  | ret => exact w
  · exact no rfl
  · exact yes rfl
-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-! Structural rules. -/
/-- A computation that asks nothing. -/
@[expose] public section
end WpEnv
end X86.User
module
namespace WpEnv
namespace X86.User
public import X86Demo.ProofInfra.Sem
theorem PlatformWp.mono {q : PlatformReq} {P Q : q.Ans → Prop} (w : PlatformWp h q P)
theorem ReqWp.mono {q : Req} {P Q : q.Ans → InstrState → Prop} (w : ReqWp h space f x q P)
theorem Runs.bind {m : Sem α} {g : α → Sem β} {Q}
theorem Runs.done {m : Sem α} {a r' Q} (e : m s.env r = .ret (a, r')) (k : Q a r' x) :
theorem Runs.lift {t : Prog α} {Q} (w : s.Wp t x fun a => Q a r) : s.Runs (X86.Sem.lift t) r x Q :=
theorem Runs.mono {m : Sem α} {P Q} (w : s.Runs m r x P) (k : ∀ a r y, P a r y → Q a r y) :
theorem Runs.when {b m Q} (yes : b = true → s.Runs m r x Q) (no : b = false → Q () r x) :
theorem Wp.bind {t : Prog α} {g : α → Prog β} {Q} (w : s.Wp t x fun a y => s.Wp (g a) y Q) :
theorem Wp.mono {t : Prog α} {P Q} (w : s.Wp t x P) (k : ∀ a y, P a y → Q a y) : s.Wp t x Q := by
variable {s : WpEnv} {r : Regs}
variable {α β : Type} {h : UserConfig} {space : AddressSpace} {f : Footprint}
