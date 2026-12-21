



















    f a
    forM f rest
    let b ← f a
    let bs ← mapM f rest
    pure (b :: bs)
  /-- A host misused the structures that control its guest. -/
  /-- After INIT, it waits for a startup signal. -/
  /-- As `halted`, but it may resume at any time. `masked` asks to wake on an interrupt that IF
  /-- Go on from the saved registers, as a switch between host and guest does. -/
  /-- It waits for an interrupt. -/
  /-- The model makes no claim about what the processor does next. -/
  bind := bind
  deriving DecidableEq
  holds back (`Processor.wakeDue`). -/
  pure := .ret
  | .ask q k => .ask q fun a => attempt (k a)
  | .ask q k => .ask q fun a => toOption (k a)
  | .ask q k, f => .ask q fun a => bind (k a) f
  | .exit (.raise _) | .exit (.stuck _) => .ret none
  | .exit (.raise e) => .ret (.inl e)
  | .exit x => .exit x
  | .exit x => .exit x
  | .exit x, _ => .exit x
  | .ret a => .ret (.inr a)
  | .ret a => .ret (some a)
  | .ret a, f => f a
  | [] => pure ()
  | [] => pure []
  | a :: rest => do
  | a :: rest => do
  | ask (q : Req) (k : q.Ans → Prog α)
  | controlBlock
  | exit (x : Exit)
  | halted
  | instruction | memory | system | staleCode
  | raise (e : Exception)
  | resume
  | ret (a : α)
  | shutdown
  | stop (s : Stop)
  | stuck (reason : Unmodelled)
  | waitForSipi
  | waiting (masked : Bool)
-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-! The free monad over `Req`, with early exits. An instruction that loads from `loc` and returns
/-- `none` if the tree faults or is stuck. -/
/-- `shows d` if it `matters`, and otherwise false without asking. -/
/-- A computation that interacts with the machine through requests. -/
/-- How a computation ends early. The saved registers stay. -/
/-- Return a fault instead of raising it. -/
/-- What the model leaves out at a stuck state: an encoding, a kind of memory or caching, a system
/-- Why a processor runs nothing. -/
@[expose] public section
@[inline_if_reduce] def bind : Prog α → (α → Prog β) → Prog β
abbrev showsIf (d : Choice) (matters : Bool) : Prog Bool := if matters then shows d else pure false
def anyBool : Prog Bool := do return (← anyUpTo 1) != 0
def anyUpTo (bound : Nat) : Prog Nat := if bound == 0 then pure 0 else request (.any bound)
def attempt : Prog α → Prog (Sum Exception α)
def forM (f : α → Prog Unit) : List α → Prog Unit
def mapM (f : α → Prog β) : List α → Prog (List β)
def request (q : Req) : Prog q.Ans := .ask q .ret
def shows (d : Choice) : Prog Bool := request (.choice d)
def toOption : Prog α → Prog (Option α)
end Prog
end X86
feature, or running code that changed after it was fetched. -/
inductive Exit
inductive Prog (α : Type)
inductive Stop
inductive Unmodelled
instance : Monad Prog where
module
namespace Prog
namespace X86
processors can run between any two requests of an instruction. -/
public import X86.Machine.Request
public import X86.State.Interrupt
the value is `ask (.load loc) fun v => ret v`. The machine answers one request per step, so other
variable {α β : Type}
