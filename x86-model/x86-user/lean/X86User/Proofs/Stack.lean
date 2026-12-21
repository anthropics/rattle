-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
module

public import X86User.Exec.Stack

/-! Memory that holds the pieces of a valid request is an `Initial` stack. -/

@[expose] public section
namespace X86.User.Linux.Stack.Args
variable (q : Args) (top : Nat)

attribute [local simp] AT_NULL AT_PLATFORM AT_RANDOM AT_EXECFN

theorem initial {read : ByteView} (valid : q.valid top = true)
    (stored : ∀ p ∈ q.pieces top, read.Contains p.1 p.2) :
    Initial read (.ofNat 64 (q.rsp top)) q.path q.args q.env (q.fullAuxv top) := by
  simp only [Args.valid, Bool.and_eq_true, List.all_eq_true, ltb_iff] at valid
  obtain ⟨⟨⟨noZero, keys⟩, room⟩, small⟩ := valid
  simp at keys
