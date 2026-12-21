

















      { issuer := i, target := j, request := f, expired := false } }
    before.all fun x => x.1 != i || (m == .init && x.2.boots)
    let h := owner cfg i scope
    shootdowns := s.shootdowns ++ (List.finRange n).map fun j =>
    { s with msr := s.msr.set h ((s.msr.get h).set index v) }
  ((List.finRange n).filter fun i => m.dest.includes (cfg.cpu i).apicId).map fun i => (i, m.signal)
  (cfg.msrScope index).map fun scope => (s.msr.get (owner cfg i scope)).get index
  (issuer target : Fin n)
  /-- Only stale pages are left to drop. -/
  /-- Signals on their way, with their targets, oldest first. -/
  cfg.profile.allows .startupUnordered || !m.boots ||
  deriving DecidableEq, Hashable
  expired : Bool
  if i == x.issuer then .invlpgbPassesIssuer else .invlpgbPassesTarget
  inFlight : List (Fin n × ApicSignal)
  match cfg.msrScope index with
  msr : Table (MsrOwner n) (Table (Bits 32) (Bits 64))
  request : TlbFlush
  shootdowns : List (PendingShootdown n)
  time : Table (Fin n) Nat
  { s with
  { s with inFlight := s.inFlight ++ signals }
  | .core => .core (cfg.topology.core i)
  | .processor => .processor i
  | .socket => .socket (cfg.topology.socket (cfg.topology.core i))
  | core (k : Nat)
  | none => s
  | processor (i : Fin n)
  | socket (k : Nat)
  | some scope =>
-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-! State outside processors and memory: model-specific registers (MSRs), which processors may
/-- The unit that holds a copy of a model-specific register. -/
/-- What lets the shootdown pass the buffered stores of processor `i`. -/
/-- Whether `m` may reach processor `i` ahead of the signals sent `before` it. INIT may always
@[expose] public section
def getMsr (i : Fin n) (index : Bits 32) : Option (Bits 64) :=
def mayArrive (before : List (Fin n × ApicSignal)) (i : Fin n) (m : ApicSignal) : Bool :=
def owner (i : Fin n) : MsrScope → MsrOwner n
def PendingShootdown.passing {n : Nat} (x : PendingShootdown n) (i : Fin n) : Choice :=
def post (signals : List (Fin n × ApicSignal)) : Platform n :=
def setMsr (i : Fin n) (index : Bits 32) (v : Bits 64) : Platform n :=
def shootdownPending (i : Fin n) : Bool := s.shootdowns.any (·.issuer == i)
def startShootdown (i : Fin n) (f : TlbFlush) : Platform n :=
def targets (m : ApicMessage) : List (Fin n × ApicSignal) :=
def tick (i : Fin n) : Platform n := { s with time := s.time.set i (s.time.get i + 1) }
end Platform
end X86
inductive MsrOwner (n : Nat)
module
namespace Platform
namespace X86
output are left open for devices. -/
pass a startup signal. -/
public import X86.Machine.Processor
share, a clock per processor, and interrupt messages and TLB shootdowns on their way. Port input and
structure PendingShootdown (n : Nat) where
structure Platform (n : Nat) where
variable {n : Nat} (cfg : Config n) (s : Platform n)
