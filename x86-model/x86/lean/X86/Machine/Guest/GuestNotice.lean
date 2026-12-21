-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
module

public import X86.State.Interrupt

/-! Points inside an instruction or a delivery at which a guest may exit. -/

@[expose] public section
namespace X86

inductive TaskSource | call | iret | jump | gate
  deriving DecidableEq

structure TaskRequest where
  target : Selector
  source : TaskSource
  errorCode : Option (Bits 64)
  /-- The registers that the old task would save. -/
