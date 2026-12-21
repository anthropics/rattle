-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
module

public import X86.Machine.Step

/-! The events of a run, and the order in which they take effect. -/

@[expose] public section
namespace X86
variable {n : Nat} {α : Type}

def MemEvent.isData : MemEvent → Bool
  | .load _ | .store _ _ | .rmw _ _ | .fence _ => true
  | .fetch _ _ | .prefetch _ | .walkRead _ _ | .walkUpdate _ => false

/-- The load, store, update or fence of a step, whether memory or bytes read `early` answer it. -/
def Label.dataAccess : Label n → Option (Agent (Fin n) × MemEvent)
  | .processor i (.memory e) | .processor i (.early e) =>
    if e.isData then some (.processor i, e) else none
  | .device d e => some (.device d, e.event)
  | .processor _ _ | .memory _ | .deviceInterrupt _ | .tick _ | .timer _ _ | .shootdown _
  | .silent => none

/-- No bytes are held, and a read ahead cannot miss a flag in a shared byte. -/
def ReadAhead.unused (shared : PAddr → Bool) (x : ReadAhead) : Bool :=
  x.reads.isEmpty && !x.marked.any (shared ·.addr)

/-- The event may take effect before it shows. An early answer takes effect when its bytes were
