-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
module

public import X86.Machine.Machine

/-! How a processor carries out a broadcast invalidation, and what it waits for. -/

@[expose] public section
namespace X86
variable {n : Nat} {Mem : Type}

/-- The target of `x` drops its early reads and the translations that `x` names, only stale ones if
`x` has expired. `rest` is still pending. -/
def Machine.shootdown (s : Machine n Mem) (x : PendingShootdown n)
    (rest : List (PendingShootdown n)) : Machine n Mem :=
  let c := s.processors.get x.target
  let mmu :=
    if x.expired then c.mmu.sweep c.regs.paging x.request
    else c.mmu.change c.regs.paging (.flush x.request)
  { s with
    processors := s.processors.set x.target { c with mmu := mmu, readAhead := none }
    platform.shootdowns := rest }

/-- The translations of `x` expire at its target, and the rest of `x` stays pending. -/
def Machine.splitShootdown (s : Machine n Mem) (x : PendingShootdown n)
    (rest : List (PendingShootdown n)) : Machine n Mem :=
  let c := s.processors.get x.target
  { s with
