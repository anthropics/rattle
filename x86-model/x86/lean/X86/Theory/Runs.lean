










      (start : Reordered passes xs (before ++ x :: y :: after)) (allowed : passes y x) :
      Reordered passes xs (before ++ y :: x :: after)
    if e.isData then some (.processor i, e) else none
  x.reads.isEmpty && !x.marked.any (shared ·.addr)
  | .device d e => some (.device d, e.event)
  | .early _ | .memory (.store _ _) | .memory (.fence _) => true
  | .fetch _ _ | .prefetch _ | .walkRead _ _ | .walkUpdate _ => false
  | .load _ | .store _ _ | .rmw _ _ | .fence _ => true
  | .memory (.fence .drain) => false
  | .memory (.walkRead _ _) => false
  | .memory _ | .early _ | .raise _ | .interrupt _ => true
  | .platform (.portIn _) _ | .platform (.portOut _ _) _ => true
  | .processor _ _ | .memory _ | .deviceInterrupt _ | .tick _ | .timer _ _ | .shootdown _
  | .processor _ e, _ => e.moves
  | .processor i (.memory e) | .processor i (.early e) =>
  | .processor i e, .processor j f => e.moves && (i != j || !f.blocks)
  | .silent => none
  | .speculative _ | .evict => false
  | .tau | .memory _ | .platform _ _ | .receive _ | .commit _ _ | .raise _ | .interrupt _
  | .tau | .platform _ _ | .receive _ | .commit _ _ | .speculative _ | .evict => false
  | _, _ => false
  | same : Reordered passes xs xs
  | swap (before : List α) (x y : α) (after : List α)
-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-! The events of a run, and the order in which they take effect. -/
/-- An event that moves passes all but the blocking events of its own processor. So each agent's
/-- Later events of the same processor stay behind it. -/
/-- No bytes are held, and a read ahead cannot miss a flag in a shared byte. -/
/-- The event may take effect before it shows. An early answer takes effect when its bytes were
/-- The load, store, update or fence of a step, whether memory or bytes read `early` answer it. -/
/-- The orders reached by moving an element ahead of one that it `passes`. -/
@[expose] public section
def Label.dataAccess : Label n → Option (Agent (Fin n) × MemEvent)
def Label.passes : (later earlier : Label n) → Bool
def MemEvent.isData : MemEvent → Bool
def ProcessorEvent.blocks : ProcessorEvent → Bool
def ProcessorEvent.moves : ProcessorEvent → Bool
def ReadAhead.unused (shared : PAddr → Bool) (x : ReadAhead) : Bool :=
end X86
inductive Reordered (passes : (later earlier : α) → Bool) (xs : List α) : List α → Prop
loads, stores, updates and fences stay in order. -/
module
namespace X86
public import X86.Machine.Step
read. So do the stores, and the fences other than `drain`, that its processor made in between. -/
variable {n : Nat} {α : Type}
