-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
module

public import X86.Insn.ReadWrite
public import X86.Arith.Scalar

/-! Setting flags, some of them undefined. -/

@[expose] public section
namespace X86.Insn
open Sem

variable {n : Nat}

/-- What an operation does to the flags. -/
inductive FlagChange
  | exact (set : Flags → Flags)
