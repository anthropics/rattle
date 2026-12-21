



















      simp_all [expand, pinning, Thread.pinnedForWrite, List.flatMap_replicate]
    (if t.isAbsent then [] else [first + gap]) ++ numbers rest (first + gap + 1)
    cases held : x.2.pinned <;>
    else cons gap u (set rest (i - gap - 1) t)
    else if i = gap then cons gap t rest
    fun_induction set l i t <;> grind [expand, expand_cons]
    fun_induction set l i t generalizing j <;> grind [expand, expand_cons]
    if i < gap then .absent else if i = gap then t else get rest (i - gap - 1)
    if i < gap then cons i t ((gap - i - 1, u) :: rest)
    l.expand.flatMap Thread.pinnedForWrite = l.pinning.flatMap Thread.pinnedForWrite := by
  fun_cases cons i t l <;> simp [expand, ← List.replicate_append_replicate]
  fun_induction get l i <;> grind [expand]
  have : Thread.pinnedForWrite (.absent : Thread I κ) = [] := rfl
  induction l <;> simp_all [expand, next] <;> omega
  induction l with
  induction t <;> simp_all [of, expand, expand_cons]
  l.filterMap fun (_, t) => if t.pinned.isEmpty then none else t
  refine Threads.ext ?_ fun j => ?_
  rw [Threads.get_eq]
  | (gap, _) :: _, 0 => gap
  | (gap, _) :: rest, k + 1 => gap + 1 + number rest k
  | (gap, t) :: rest => .replicate gap .absent ++ t :: expand rest
  | (gap, t) :: rest, first =>
  | (gap, t) :: rest, i =>
  | (gap, u) :: rest, i, t =>
  | .absent, (more, t) :: rest => (gap + 1 + more, t) :: rest
  | [] => []
  | [], _ => .absent
  | [], _ => 0
  | [], _ => []
  | [], i, t => [(i, t)]
  | cons x =>
  | nil => rfl
  | t, rest => (gap, t) :: rest
  · rw [Threads.get_set', Threads.get_eq, Threads.get_eq]
  · rw [Threads.length_set]
-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-! The list of threads, at a cost that does not grow with those that have ended. -/
/-- The number of the next thread. -/
/-- The number of the thread at position `k`, or `next`. -/
/-- The numbers of the threads that are present. -/
/-- Threads, each with the number of absent ones before it. -/
abbrev Live (I : Interface) (κ : Type) : Type := List (Nat × Thread I κ)
def cons (gap : Nat) : Thread I κ → Live I κ → Live I κ
def expand : Live I κ → Threads I κ
def get : @& Live I κ → Nat → Thread I κ
def next (l : Live I κ) : Nat := (l.map (·.1 + 1)).sum
def number : @& Live I κ → (k : Nat) → Nat
def numbers : Live I κ → (first : Nat := 0) → List Nat
def of (t : Threads I κ) : Live I κ := t.foldr (cons 0) []
def pinning (l : Live I κ) : Threads I κ :=
def set : Live I κ → Nat → Thread I κ → Live I κ
end Live
end X86.User.Runner
import X86User.Machine.Pins
import X86User.Proofs.Threads
namespace Live
namespace X86.User.Runner
theorem expand_cons : (cons i t l).expand = .replicate i .absent ++ t :: l.expand := by
theorem expand_of (t : Threads I κ) : (of t).expand = t := by
theorem expand_set : (l.set i t).expand = l.expand.set i t := by
theorem get_expand : l.expand.get i = l.get i := by
theorem length_expand : l.expand.length = l.next := by
theorem pinned_expand :
variable (l : Live I κ) (i : Nat) (t : Thread I κ)
variable {I : Interface} {κ : Type}
