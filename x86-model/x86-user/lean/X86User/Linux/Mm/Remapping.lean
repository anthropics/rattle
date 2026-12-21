-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
module

public import X86User.Linux.Vdso

/-! What a call that changes the address space owes to other calls under way. -/

@[expose] public section
namespace X86.User.Linux

/-- After the step, what calls under way rely on must still hold. -/
def checkedRequest (q : KernelReq interface State) : M q.Ans := do
  let a ← request q
  let x ← get
  demand (x.seeds.all (fun s => s.2.all (x.seed · == some s.1))
    && x.expectedFaults.all (x.bufferMustFault ·.2))
  pure a

/-- A call that changes the space must not disturb calls under way. -/
