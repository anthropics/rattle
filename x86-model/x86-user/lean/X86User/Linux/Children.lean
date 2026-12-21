











      if c.pid == id then { c with born := c.born.or (some births) } else c } }
    admitIf (· != negErrno ESRCH || !(x.childrenSince i start).any (·.pid == id)) a.result x)
    births := births + 1
    c.parent == x.pid && c.born.any (· <ᵇ start.family.births) && (calm || c.inModel)
    children := x.family.children.map fun c =>
    else c
    if last && c.inModel && c.pid == x.pid then { c with inModel := false, status := x.groupExit }
  (onChildren (·.map leave) (forgetChildren (fun _ => gone) x)).family
  forgetChildren (fun _ => a.handler == SIG_IGN || has a.flags SA_NOCLDWAIT) x
  forgetIfDeclined (onChildren (fun old => if known then new :: old else old) x)
  let a := x.actions.get SIGCHLD
  let births := x.family.births
  let calm := x.family.waiters.all fun j => j == i || !x.threads.contains j
  let gone := last || x.family.waiters.contains i
  let known := flags.field 0 8 == SIGCHLD && !has flags CLONE_PARENT
  let last := x.threads.all (· == i)
  let leave := fun (c : KnownChild) =>
  let new : KnownChild := ⟨x.pid, id, none, inModel, none⟩
  let start ← get
  onChildren (·.filter fun c => c.parent != x.pid || !gone c) x
  world.interpret (onReply fun a x =>
  x.family.children.filter fun c =>
  { x with family := { x.family with
  { x with family := { x.family with children := f x.family.children } }
-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-! A child stays until its parent collects it, unless the action for SIGCHLD declines that. -/
/-- A call that names a child finds it. -/
/-- After thread `i` has ended. If it was waiting, it may have collected any child. -/
/-- The children that a call of thread `i` has been sure to find since `start`. -/
/-- These children of the current process may be gone. -/
@[expose] public section
def addChild (flags id : U64) (inModel : Bool) (x : State) : State :=
def countBirth (id : U64) (x : State) : State :=
def findingChild (i : Nat) (id : U64) (world : M U64) : M U64 := do
def forgetChildren (gone : KnownChild → Bool) (x : State) : State :=
def forgetIfDeclined (x : State) : State :=
def onChildren (f : List KnownChild → List KnownChild) (x : State) : State :=
def State.childrenSince (x : State) (i : Nat) (start : State) : List KnownChild :=
def State.familyWithout (x : State) (i : Nat) : Family :=
end X86.User.Linux
module
namespace X86.User.Linux
public import X86User.Linux.Descriptors
