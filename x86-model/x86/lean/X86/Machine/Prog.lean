-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
module

public import X86.State.Interrupt
public import X86.Machine.Request

/-! The free monad over `Req`, with early exits. An instruction that loads from `loc` and returns
the value is `ask (.load loc) fun v => ret v`. The machine answers one request per step, so other
processors can run between any two requests of an instruction. -/

@[expose] public section
namespace X86

/-- What the model leaves out at a stuck state: an encoding, a kind of memory or caching, a system
feature, or running code that changed after it was fetched. -/
inductive Unmodelled
  | instruction | memory | system | staleCode
  /-- A host misused the structures that control its guest. -/
  | controlBlock
  deriving DecidableEq

/-- Why a processor runs nothing. -/
inductive Stop
  /-- It waits for an interrupt. -/
  | halted
  /-- As `halted`, but it may resume at any time. `masked` asks to wake on an interrupt that IF
  holds back (`Processor.wakeDue`). -/
  | waiting (masked : Bool)
  | shutdown
  /-- After INIT, it waits for a startup signal. -/
  | waitForSipi

/-- How a computation ends early. The saved registers stay. -/
inductive Exit
  | raise (e : Exception)
  | stop (s : Stop)
  /-- Go on from the saved registers, as a switch between host and guest does. -/
  | resume
  /-- The model makes no claim about what the processor does next. -/
  | stuck (reason : Unmodelled)

/-- A computation that interacts with the machine through requests. -/
inductive Prog (α : Type)
  | ret (a : α)
  | exit (x : Exit)
  | ask (q : Req) (k : q.Ans → Prog α)

namespace Prog
variable {α β : Type}
