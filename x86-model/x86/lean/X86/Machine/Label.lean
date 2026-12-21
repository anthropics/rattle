-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
module

public import X86.Machine.Platform

/-! What a step of the machine shows. -/

@[expose] public section
namespace X86

inductive Label (n : Nat)
  | processor (i : Fin n) (e : ProcessorEvent)
  /-- An internal step of the memory system, such as a store leaving a buffer. -/
  | memory (a : Agent (Fin n))
  | device (d : Nat) (e : DeviceAccess)
  | deviceInterrupt (m : ApicMessage)
  /-- The clock of a processor advances. -/
  | tick (i : Fin n)
  /-- A timer of processor `i` counts down or fires. -/
  | timer (i : Fin n) (which : TimerKind)
  /-- A processor drops translations for INVLPGB. -/
  | shootdown (x : PendingShootdown n)
  /-- A step of another part of a larger system. The machine itself never takes it. -/
