-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import X86User.Machine.Pins
import X86User.Proofs.Threads

/-! The list of threads, at a cost that does not grow with those that have ended. -/
namespace X86.User.Runner

/-- Threads, each with the number of absent ones before it. -/
abbrev Live (I : Interface) (κ : Type) : Type := List (Nat × Thread I κ)

namespace Live
variable {I : Interface} {κ : Type}

def expand : Live I κ → Threads I κ
  | [] => []
  | (gap, t) :: rest => .replicate gap .absent ++ t :: expand rest

def cons (gap : Nat) : Thread I κ → Live I κ → Live I κ
  | .absent, (more, t) :: rest => (gap + 1 + more, t) :: rest
  | t, rest => (gap, t) :: rest

def of (t : Threads I κ) : Live I κ := t.foldr (cons 0) []

def get : @& Live I κ → Nat → Thread I κ
  | [], _ => .absent
  | (gap, t) :: rest, i =>
    if i < gap then .absent else if i = gap then t else get rest (i - gap - 1)

def set : Live I κ → Nat → Thread I κ → Live I κ
  | [], i, t => [(i, t)]
  | (gap, u) :: rest, i, t =>
    if i < gap then cons i t ((gap - i - 1, u) :: rest)
    else if i = gap then cons gap t rest
    else cons gap u (set rest (i - gap - 1) t)

/-- The number of the next thread. -/
def next (l : Live I κ) : Nat := (l.map (·.1 + 1)).sum

/-- The number of the thread at position `k`, or `next`. -/
def number : @& Live I κ → (k : Nat) → Nat
  | [], _ => 0
  | (gap, _) :: _, 0 => gap
  | (gap, _) :: rest, k + 1 => gap + 1 + number rest k
