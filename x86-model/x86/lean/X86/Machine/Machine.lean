





  mem : Mem
  platform : Platform n
  processors : Table (Fin n) Processor
-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-! The state of a machine with `n` processors. -/
/-- `Mem` is the state of the memory system. -/
/-- The machine over x86 memory. -/
@[expose] public section
abbrev X86Machine (n : Nat) := Machine n (Memory (Fin n))
end X86
module
namespace X86
public import X86.Machine.Platform
structure Machine (n : Nat) (Mem : Type) where
