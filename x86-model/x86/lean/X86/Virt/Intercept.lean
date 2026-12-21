-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
module

public import X86.Insn.Instr
public import X86.Virt.Supervise

/-! An intercepted instruction raises some of its faults and then exits. The vendors differ on
which. SDM 3C 28.1.1, APM 2 15.9. -/

@[expose] public section
namespace X86
open Insn Sem

/-- Requests that only look at the processor's settings. -/
def Req.isCheck : Req → Bool
  | .any _ | .choice _ | .platform (.readMsr _) | .readApic => true
  | _ => false

/-- The faults that a program raises before its first request outside `passes`. A stuck program has
reached its effect. -/
def Prog.faultsWhile {α : Type} (passes : Req → Bool) : Prog α → Prog Unit
  | .exit (.raise e) => .exit (.raise e)
  | .ret _ | .exit _ => .ret ()
  | .ask q k =>
    match passes q with
    | true => .ask q fun a => faultsWhile passes (k a)
    | false => .ret ()

/-- The same program, with each reading of the clock changed by `f`. -/
def Prog.mapClock {α : Type} (f : Nat → Nat) : Prog α → Prog α
  | .ask (.platform .clock) k => .ask (.platform .clock) fun time => mapClock f (k (f time))
  | .ask q k => .ask q fun a => mapClock f (k a)
  | t => t

namespace Virt
