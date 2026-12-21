























      (.node k a .leaf .leaf)
    (keeps : get (.const a) j t p = a → g j = a) : get (.const a) j (redo g t) p = g j := by
    (keeps : t.get j = [] → g j = []) : (t.refill g).get j = g j := by
    (same : j = k → q = p) :
    (t.map g).get j = g (t.get j) := by
    (t.set k a).get j = if j == k then a else t.get j := by
    .patched f inferInstance (fun j => (hash j % 0x4000000000000000).toNat)
    else .node k a even (set j b odd (path / 2))
    else if path % 2 == 0 then .node k a (set j b even (path / 2)) odd
    else if path % 2 == 0 then get other j even (path / 2) else get other j odd (path / 2)
    get (other.map f) j (map f t) p = f (get other j t p) := by
    get other j (set k a t p) q = if j == k then a else get other j t q := by
    if j == k then .node k b even odd
    if j == k then a
    refine (@Trie.get_set _ _ eq f changes k j a _ _ (congrArg path)).trans ?_
    simp only [get, beq_iff_eq]
    simp_all only [get, beq_iff_eq, ite_true, ite_false, ite_self, false_implies, true_implies]
  all_goals simp_all only [get, redo, beq_iff_eq, ite_true, ite_false, implies_true]
  cases t with
  cases t with
  fun_cases refill g t
  fun_induction get (.const a) j t p
  fun_induction set k a t p generalizing q <;> rcases Decidable.em (j = k) with rfl | h <;>
  induction t generalizing p with
  next eq path changes => exact @Trie.get_redo _ _ eq [] g changes j _ keeps
  | .const a => .const (g a)
  | .const a => fun _ => a
  | .fn f => .fn fun k => g (f k)
  | .fn f => f
  | .leaf => .leaf
  | .leaf => .leaf
  | .leaf, _ => .node j b .leaf .leaf
  | .leaf, _ => other.get j
  | .node k _ even odd => .node k (g k) (redo g even) (redo g odd)
  | .node k a even odd => .node k (f a) (map f even) (map f odd)
  | .node k a even odd, path =>
  | .node k a even odd, path =>
  | .patched (.const []) eq path changes => .patched (.const []) eq path (changes.redo g)
  | .patched f _ path changes => fun k => changes.get f k (path k)
  | .patched f eq path changes => .patched (f.map g) eq path (changes.map g)
  | .patched f eq path changes, k, a => .patched f eq path (changes.set k a (path k))
  | .plain (.const []) => .plain (.const [])
  | .plain f => .plain (f.map g)
  | .plain f => f.get
  | .plain f, k, a =>
  | _ => .plain (.fn g)
  | const (a : α)
  | fn (f : κ → α)
  | leaf
  | leaf => cases other <;> rfl
  | node (k : κ) (a : α) (even odd : Trie κ α)
  | node => simp only [get, map, apply_ite f, *]
  | patched (f : Patched.Base κ α) (eq : DecidableEq κ) (path : κ → Nat) (changes : Trie κ α)
  | patched f eq path changes =>
  | patched f eq path changes => exact @Trie.get_map _ _ _ eq f g changes j _
  | plain (f : Patched.Base κ α)
  | plain f => cases f <;> rfl
  | plain f => simp only [get, set, Trie.get, ite_self]
  · exact (keeps rfl).symm
  · exact (keeps rfl).symm
  · rfl
-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-! How compiled code stores a `Table`. Lean only; it has no effect on what a table holds. -/
/-- A function with a tree of changes to it. `path` only spreads keys over the tree. -/
/-- A function, or the value of a constant one. -/
/-- A search tree that branches on the bits of a path, lowest first. -/
/-- Paths keep 62 bits of the hash, so they stay machine words. -/
/-- The function `g`, if it is empty wherever the old one is. -/
@[expose] public section
def Patched.Base.get : Base κ α → κ → α
def Patched.Base.map (g : α → β) : Base κ α → Base κ β
def Patched.get {κ α : Type} : Patched κ α → κ → α
def Patched.map {κ α β : Type} (g : α → β) : Patched κ α → Patched κ β
def Patched.refill {κ α : Type} (g : κ → List α) : Patched κ (List α) → Patched κ (List α)
def Patched.set [Hashable κ] : Patched κ α → κ → α → Patched κ α
def Trie.get (other : Patched.Base κ α) (j : κ) : Trie κ α → (path : Nat) → α
def Trie.map (f : α → β) : Trie κ α → Trie κ β
def Trie.redo (g : κ → α) : Trie κ α → Trie κ α
def Trie.set (j : κ) (b : α) : Trie κ α → (path : Nat) → Trie κ α
end X86
inductive Patched (κ α : Type)
inductive Patched.Base (κ α : Type)
inductive Trie (κ α : Type)
module
namespace X86
theorem Patched.get_map {κ α β : Type} (g : α → β) (t : Patched κ α) (j : κ) :
theorem Patched.get_refill {κ α : Type} (g : κ → List α) (t : Patched κ (List α)) (j : κ)
theorem Patched.get_set [Hashable κ] (t : Patched κ α) (k j : κ) (a : α) :
theorem Trie.get_map (other : Patched.Base κ α) (f : α → β) (t : Trie κ α) (j : κ) (p : Nat) :
theorem Trie.get_redo (a : α) (g : κ → α) (t : Trie κ α) (j : κ) (p : Nat)
theorem Trie.get_set (other : Patched.Base κ α) (t : Trie κ α) (k j : κ) (a : α) (p q : Nat)
variable [DecidableEq κ]
variable {κ α β : Type}
