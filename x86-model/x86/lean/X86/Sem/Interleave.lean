














    let i ← anyUpTo (later.takeWhile (passes · a)).length
    let later ← reorder passes rest
    let x ← interleave t (interleaveAll rest)
    match ← anyBool with
    pure (later.take i ++ a :: later.drop i)
    pure (x.1 :: x.2)
    | false => resume (.ask q k)
    | true => .ask q fun a => overtake resume (k a)
  if xs.length ≤ᵇ 1 then pure false else shows d
  if ← reorders d ts then interleaveAll ts else mapM (fun t => t) ts
  if ← reorders d xs then permute xs else pure xs
  if ← shows d then interleave t u else do pure (← t, ← u)
  | .ask q k => do
  | .ask q k, u => overtake (fun rest => .ask q fun a => interleave (k a) rest) u
  | .exit x => do if ← anyBool then .exit x else resume (.exit x)
  | .exit x, u => overtake (fun _ => .exit x) u
  | .ret a, u => do return (a, ← u)
  | .ret b => resume (.ret b)
  | [] => pure []
  | [] => pure []
  | a :: rest => do
  | t :: rest => do
-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-! Orders and interleavings of requests. -/
/-- Any interleaving under `d`, otherwise in sequence. -/
/-- Any order in which an element moves ahead of an earlier one only if it `passes` it. -/
/-- Any permutation under `d`, otherwise the list itself. -/
/-- Every interleaving of two trees' requests. -/
/-- Issue any number of the given tree's requests, then hand the rest to `resume`. An exit may
/-- Whether to reorder `xs`, asked only if it has two elements or more. -/
@[expose] public section
def interleave : Prog α → Prog β → Prog (α × β)
def interleaveAll : List (Prog α) → Prog (List α)
def overtake (resume : Prog β → Prog γ) : Prog β → Prog γ
def par (d : Choice) (t : Prog α) (u : Prog β) : Prog (α × β) := do
def parAll (d : Choice) (ts : List (Prog α)) : Prog (List α) := do
def permute (xs : List α) : Prog (List α) := reorder (fun _ _ => true) xs
def reorder (passes : (later earlier : α) → Bool) : List α → Prog (List α)
def reorders (d : Choice) (xs : List α) : Prog Bool :=
def shuffle (d : Choice) (xs : List α) : Prog (List α) := do
end Prog
end X86
instead end the result at once. -/
module
namespace Prog
namespace X86
public import X86.Machine.Prog
variable {α β γ : Type}
