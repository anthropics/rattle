






      || (!x.inVfork && x.singleThreaded && !x.mayGrowTo (pageOf old)))
    demand (x.stack.limit == limit
    let limit := u64At (← copyFromUser new 16) 0
    let result ← world
    let x ← get
    modifyMm fun y => { y with stack.limit := limit }
    pure result
    store old (← get).stack.limit.toBytes
    when (old != 0#64) (void (pinRead old 16))
  else do
  else world who
  if resource.field 0 32 != RLIMIT_STACK || new == 0#64 then world
  if who == own || who == 0#64 then setRlimit resource new old (getRlimit resource old (world 0#64))
  let own := ((← get).task i).tid
  let result ← world
  let world := fun shown => external i .prlimit64 [shown, resource, new, old]
  pure result
  when (resource.field 0 32 == RLIMIT_STACK && old != 0#64) do
-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-! Resource limits. The world keeps them, except the soft limit on the stack and `fdLimit`. -/
/-- `getrlimit` or `prlimit64`. The stack's soft limit is `stack.limit`, whatever the world says. -/
/-- If `who` is the calling thread, the request shows zero instead. -/
/-- Only a lone thread may change the soft limit on the stack. Linux stores the old limit at `old`
@[expose] public section
after the change, so the stack must have reached that. -/
def getRlimit (resource old : U64) (world : M U64) : M U64 := do
def prlimit (i : Nat) (who resource new old : U64) : M U64 := do
def setRlimit (resource new old : U64) (world : M U64) : M U64 :=
end X86.User.Linux
module
namespace X86.User.Linux
public import X86User.Linux.External.Marshal
