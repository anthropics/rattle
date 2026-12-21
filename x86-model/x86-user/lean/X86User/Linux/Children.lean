-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
module

public import X86User.Linux.Descriptors

/-! A child stays until its parent collects it, unless the action for SIGCHLD declines that. -/

@[expose] public section
namespace X86.User.Linux

def onChildren (f : List KnownChild → List KnownChild) (x : State) : State :=
  { x with family := { x.family with children := f x.family.children } }

/-- These children of the current process may be gone. -/
def forgetChildren (gone : KnownChild → Bool) (x : State) : State :=
  onChildren (·.filter fun c => c.parent != x.pid || !gone c) x

def forgetIfDeclined (x : State) : State :=
  let a := x.actions.get SIGCHLD
  forgetChildren (fun _ => a.handler == SIG_IGN || has a.flags SA_NOCLDWAIT) x

def addChild (flags id : U64) (inModel : Bool) (x : State) : State :=
  let known := flags.field 0 8 == SIGCHLD && !has flags CLONE_PARENT
  let new : KnownChild := ⟨x.pid, id, none, inModel, none⟩
  forgetIfDeclined (onChildren (fun old => if known then new :: old else old) x)

def countBirth (id : U64) (x : State) : State :=
