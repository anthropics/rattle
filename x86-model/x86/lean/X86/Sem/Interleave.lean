-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
module

public import X86.Machine.Prog

/-! Orders and interleavings of requests. -/

@[expose] public section
namespace X86

namespace Prog
variable {α β γ : Type}

/-- Whether to reorder `xs`, asked only if it has two elements or more. -/
def reorders (d : Choice) (xs : List α) : Prog Bool :=
  if xs.length ≤ᵇ 1 then pure false else shows d

/-- Any order in which an element moves ahead of an earlier one only if it `passes` it. -/
def reorder (passes : (later earlier : α) → Bool) : List α → Prog (List α)
  | [] => pure []
  | a :: rest => do
    let later ← reorder passes rest
    let i ← anyUpTo (later.takeWhile (passes · a)).length
    pure (later.take i ++ a :: later.drop i)

def permute (xs : List α) : Prog (List α) := reorder (fun _ _ => true) xs

/-- Any permutation under `d`, otherwise the list itself. -/
def shuffle (d : Choice) (xs : List α) : Prog (List α) := do
  if ← reorders d xs then permute xs else pure xs

