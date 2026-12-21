-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
module

public import X86.Sem.ShadowFrame
public import X86.Delivery.TaskState

/-! Each task has a shadow stack that starts at a token. A call leaves its frame there, and IRET
takes it back. SDM 3A 10.3, APM 2 12.3.2. -/

@[expose] public section
namespace X86
open Sem
namespace Tss

def resumesInUserMode (t : Tss) : Sem Bool := do
  let (rflags, cs) ← par (t.read (t.slotOf .flags)) (t.readSelector (t.slotOf (.selector .cs)))
  pure ((SystemFlags.ofBits rflags).vm || cs.rpl == ring3)

/-- IRET frees the stack while the old address space is loaded. A return from the kernel to user
code finds no frame. -/
def unwindShadow (new : Tss) : Sem (Option ShadowFrame) := do
  let r ← regs
  if !r.inUserMode && (← new.resumesInUserMode) then do
    freeToken r r.ssp
    pure none
  else do
    let frame ← ShadowFrame.read
