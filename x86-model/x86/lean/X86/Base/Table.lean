-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
module

public import X86.Base.Prelude
public import X86.Base.Trie

@[expose] public section
namespace X86

/-- A total map: register files, memory, per-processor state. -/
structure Table (κ α : Type) where
  lookup : κ → α
  /-- The same map in a form that compiled code updates quickly. -/
  stored : Squash { p : Patched κ α // p.get = lookup } := .mk ⟨.plain (.fn lookup), rfl⟩

namespace Table
variable {κ α : Type}

def ofFn (f : κ → α) : Table κ α := { lookup := f }

def const (a : α) : Table κ α := { lookup := fun _ => a }

@[noinline] def get (t : Table κ α) (k : κ) : α := t.lookup k

def set [DecidableEq κ] [Hashable κ] (t : Table κ α) (k : κ) (a : α) : Table κ α :=
  { lookup := fun j => if j == k then a else get t j }

def map {β : Type} (t : Table κ α) (f : α → β) : Table κ β := { lookup := fun k => f (get t k) }

/-- New values for `count` keys from `first` on. -/
def cover (t : Table Nat α) (first count : Nat) (f : Nat → α) : Table Nat α :=
  { lookup := fun k => if first ≤ᵇ k && k <ᵇ first + count then f k else get t k }

@[simp] theorem get_ofFn (f : κ → α) (k : κ) : get (ofFn f) k = f k := rfl

@[simp] theorem get_const (a : α) (k : κ) : get (const a) k = a := rfl

theorem get_set [DecidableEq κ] [Hashable κ] (t : Table κ α) (k j : κ) (a : α) :
    get (set t k a) j = if j == k then a else get t j := rfl

@[simp] theorem get_map {β : Type} (t : Table κ α) (f : α → β) (k : κ) :
    get (map t f) k = f (get t k) := rfl

@[ext] theorem ext (t u : Table κ α) (h : ∀ k, get t k = get u k) : t = u := by
  obtain ⟨⟨f, x⟩, ⟨g, y⟩⟩ := t, u
  obtain rfl : f = g := funext h
  exact congrArg _ (Subsingleton.elim x y)

