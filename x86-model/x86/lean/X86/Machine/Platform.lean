-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
module

public import X86.Machine.Processor

/-! State outside processors and memory: model-specific registers (MSRs), which processors may
share, a clock per processor, and interrupt messages and TLB shootdowns on their way. Port input and
output are left open for devices. -/

@[expose] public section
namespace X86

/-- The unit that holds a copy of a model-specific register. -/
inductive MsrOwner (n : Nat)
  | processor (i : Fin n)
  | core (k : Nat)
  | socket (k : Nat)
  deriving DecidableEq, Hashable

structure PendingShootdown (n : Nat) where
  (issuer target : Fin n)
  request : TlbFlush
  /-- Only stale pages are left to drop. -/
  expired : Bool

/-- What lets the shootdown pass the buffered stores of processor `i`. -/
def PendingShootdown.passing {n : Nat} (x : PendingShootdown n) (i : Fin n) : Choice :=
  if i == x.issuer then .invlpgbPassesIssuer else .invlpgbPassesTarget

structure Platform (n : Nat) where
  msr : Table (MsrOwner n) (Table (Bits 32) (Bits 64))
  time : Table (Fin n) Nat
  /-- Signals on their way, with their targets, oldest first. -/
  inFlight : List (Fin n × ApicSignal)
  shootdowns : List (PendingShootdown n)

namespace Platform
variable {n : Nat} (cfg : Config n) (s : Platform n)
