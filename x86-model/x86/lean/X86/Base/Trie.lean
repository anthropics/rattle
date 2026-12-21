-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
module

/-! How compiled code stores a `Table`. Lean only; it has no effect on what a table holds. -/

@[expose] public section
namespace X86

/-- A search tree that branches on the bits of a path, lowest first. -/
inductive Trie (κ α : Type)
  | leaf
  | node (k : κ) (a : α) (even odd : Trie κ α)

variable {κ α β : Type}

def Trie.map (f : α → β) : Trie κ α → Trie κ β
  | .leaf => .leaf
  | .node k a even odd => .node k (f a) (map f even) (map f odd)

def Trie.redo (g : κ → α) : Trie κ α → Trie κ α
  | .leaf => .leaf
  | .node k _ even odd => .node k (g k) (redo g even) (redo g odd)

/-- A function, or the value of a constant one. -/
inductive Patched.Base (κ α : Type)
  | fn (f : κ → α)
  | const (a : α)

def Patched.Base.get : Base κ α → κ → α
  | .fn f => f
  | .const a => fun _ => a

def Patched.Base.map (g : α → β) : Base κ α → Base κ β
  | .fn f => .fn fun k => g (f k)
  | .const a => .const (g a)

variable [DecidableEq κ]

def Trie.get (other : Patched.Base κ α) (j : κ) : Trie κ α → (path : Nat) → α
  | .leaf, _ => other.get j
  | .node k a even odd, path =>
    if j == k then a
    else if path % 2 == 0 then get other j even (path / 2) else get other j odd (path / 2)

def Trie.set (j : κ) (b : α) : Trie κ α → (path : Nat) → Trie κ α
  | .leaf, _ => .node j b .leaf .leaf
  | .node k a even odd, path =>
    if j == k then .node k b even odd
    else if path % 2 == 0 then .node k a (set j b even (path / 2)) odd
    else .node k a even (set j b odd (path / 2))

theorem Trie.get_set (other : Patched.Base κ α) (t : Trie κ α) (k j : κ) (a : α) (p q : Nat)
    (same : j = k → q = p) :
    get other j (set k a t p) q = if j == k then a else get other j t q := by
  fun_induction set k a t p generalizing q <;> rcases Decidable.em (j = k) with rfl | h <;>
    simp_all only [get, beq_iff_eq, ite_true, ite_false, ite_self, false_implies, true_implies]

theorem Trie.get_map (other : Patched.Base κ α) (f : α → β) (t : Trie κ α) (j : κ) (p : Nat) :
