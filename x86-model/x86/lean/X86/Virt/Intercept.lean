















    (0x2000 * ·.2 + index.toNat % 0x2000)
    match passes q with
    pure ⟨⟨← Port.numbered none, size⟩, false, true, Times.repeats times, false⟩
    pure ⟨⟨← Port.numbered none, size⟩, true, true, Times.repeats times, false⟩
    | false => .ret ()
    | true => .ask q fun a => faultsWhile passes (k a)
  (input string repeated immediate : Bool)
  (m c r).mapClock fun time => (f (r.timeStamp time) - r.tscAdjust).toNat
  (ranges.zipIdx.find? (·.1 / 0x2000 == index.toNat / 0x2000)).map
  lift ((← detach (scratch m)).faultsWhile passes)
  port : Port
  | .any _ | .choice _ | .platform (.readMsr _) | .readApic => true
  | .ask (.platform .clock) k => .ask (.platform .clock) fun time => mapClock f (k (f time))
  | .ask q k =>
  | .ask q k => .ask q fun a => mapClock f (k a)
  | .counted => true
  | .exit (.raise e) => .exit (.raise e)
  | .inPort size n => do pure ⟨⟨← Port.numbered n, size⟩, true, false, false, n.isSome⟩
  | .ins size _ times => do
  | .once => false
  | .outPort size n => do pure ⟨⟨← Port.numbered n, size⟩, false, false, false, n.isSome⟩
  | .outs size _ _ times => do
  | .ret _ | .exit _ => .ret ()
  | _ => false
  | t => t
-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-! An intercepted instruction raises some of its faults and then exits. The vendors differ on
/-- Requests that only look at the processor's settings. -/
/-- Run `m` with the time-stamp counter seen through `f`. -/
/-- The faults of an instruction that has no memory operand. -/
/-- The faults that a program raises before its first request outside `passes`. A stuck program has
/-- The position of an MSR among ranges of 2000H numbers. -/
/-- The same program, with each reading of the clock changed by `f`. -/
@[expose] public section
def checksOf (i : Instr) : Sem Unit := faultsOf Req.isCheck i.dispatch
def faultsOf (passes : Req → Bool) (m : Sem Unit) : Sem Unit := do
def msrPlace (ranges : List Nat) (index : Bits 32) : Option Nat :=
def portUse : PortInstr → Sem PortUse
def PortUse.numbers (u : PortUse) : List Nat := List.range' u.port.number.toNat u.port.bytes
def Prog.faultsWhile {α : Type} (passes : Req → Bool) : Prog α → Prog Unit
def Prog.mapClock {α : Type} (f : Nat → Nat) : Prog α → Prog α
def Req.isCheck : Req → Bool
def Times.repeats : Times → Bool
def withTsc (f : Bits 64 → Bits 64) (m : Sem Unit) : Sem Unit := fun c r =>
end Virt
end X86
module
namespace Virt
namespace X86
open Insn Sem
public import X86.Insn.Instr
public import X86.Virt.Supervise
reached its effect. -/
structure PortUse where
which. SDM 3C 28.1.1, APM 2 15.9. -/
