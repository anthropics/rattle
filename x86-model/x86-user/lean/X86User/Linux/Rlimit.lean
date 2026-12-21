-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
module

public import X86User.Linux.External.Marshal

/-! Resource limits. The world keeps them, except the soft limit on the stack and `fdLimit`. -/

@[expose] public section
namespace X86.User.Linux

/-- `getrlimit` or `prlimit64`. The stack's soft limit is `stack.limit`, whatever the world says. -/
def getRlimit (resource old : U64) (world : M U64) : M U64 := do
  let result ← world
  when (resource.field 0 32 == RLIMIT_STACK && old != 0#64) do
    store old (← get).stack.limit.toBytes
  pure result

/-- Only a lone thread may change the soft limit on the stack. Linux stores the old limit at `old`
after the change, so the stack must have reached that. -/
