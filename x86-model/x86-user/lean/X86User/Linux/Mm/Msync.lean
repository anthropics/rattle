-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
module

public import X86User.Linux.Descriptors
public import X86User.Linux.Mm.Pages

/-! `msync`, which the world answers within what the pages allow. -/

@[expose] public section
namespace X86.User.Linux

/-- The result must fit the state as the call starts or as the reply comes. -/
def narrowed (fits : State → U64 → Bool) (world : M U64) : M U64 := do
  let x ← get
  world.interpret (onReply fun a y => admitIf (fun r => fits x r || fits y r) a.result y)

def State.hasHole (x : State) (p : PageRange) : Bool :=
