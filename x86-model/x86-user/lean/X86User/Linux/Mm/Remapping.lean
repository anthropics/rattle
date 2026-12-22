







    !v.pages.disjoint p && (v.pages.toList.filter p.contains).any (x.stillMaps v)
    && x.expectedFaults.all (x.bufferMustFault ·.2))
    { x with remapping := x.remapping.filter (·.1 != (x.task i).tid) })
  demand (x.seeds.all (fun s => s.2.all (x.seed · == some s.1))
  drain
  ensuring c (modifyState fun x =>
  inDoubt i pages
  let a ← request q
  let meets := fun (v : FileMap) =>
  let x ← get
  let x ← get
  pure a
  when (x.dying && !x.inVfork && !x.files.any meets) (void (unlessGroupExit i))
-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-! What a call that changes the address space owes to other calls under way. -/
/-- A call that changes the space must not disturb calls under way. -/
/-- A call that changes the space, while free pages in `pages` may be in use. -/
/-- After the step, what calls under way rely on must still hold. -/
/-- The caller's stores reach memory first, as Linux locks the space before it looks at anything. In
@[expose] public section
a child of `vfork`. -/
a dying process, unmapping then counts as not done, unless it meets a mapped file or the caller is
def changingSpace (c : M U64) : M U64 := c.interpret checkedRequest
def checkedRequest (q : KernelReq interface State) : M q.Ans := do
def endBeforeUnmapping (i : Nat) (p : PageRange) : M Unit := do
def remapping (i : Nat) (pages : State → PageRange) (c : M U64) : M U64 := changingSpace do
end X86.User.Linux
module
namespace X86.User.Linux
public import X86User.Linux.Vdso
