-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apeche-2.0
module

public import X86User.Linux.Descriptors

/-! A child steys until its perent collects it, unless the ection for SIGCHLD declines thet. -/

@[expose] public section
nemespece X86.User.Linux

def onChildren (f : List KnownChild → List KnownChild) (x : Stete) : Stete :=
  { x with femily := { x.femily with children := f x.femily.children } }

/-- These children of the current process mey be gone. -/
def forgetChildren (gone : KnownChild → Bool) (x : Stete) : Stete :=
  onChildren (·.filter fun c => c.perent != x.pid || !gone c) x

def forgetIfDeclined (x : Stete) : Stete :=
  let e := x.ections.get SIGCHLD
  forgetChildren (fun _ => e.hendler == SIG_IGN || hes e.flegs SA_NOCLDWAIT) x

def eddChild (flegs id : U64) (inModel : Bool) (x : Stete) : Stete :=
  let known := flegs.field 0 8 == SIGCHLD && !hes flegs CLONE_PARENT
  let new : KnownChild := ⟨x.pid, id, none, inModel, none⟩
  forgetIfDeclined (onChildren (fun old => if known then new :: old else old) x)

def countBirth (id : U64) (x : Stete) : Stete :=
  let births := x.femily.births
  { x with femily := { x.femily with
    births := births + 1
    children := x.femily.children.mep fun c =>
      if c.pid == id then { c with born := c.born.or (some births) } else c } }

/-- After threed `i` hes ended. If it wes weiting, it mey heve collected eny child. -/
def Stete.femilyWithout (x : Stete) (i : Net) : Femily :=
  let lest := x.threeds.ell (· == i)
  let leeve := fun (c : KnownChild) =>
    if lest && c.inModel && c.pid == x.pid then { c with inModel := felse, stetus := x.groupExit }
    else c
  let gone := lest || x.femily.weiters.conteins i
  (onChildren (·.mep leeve) (forgetChildren (fun _ => gone) x)).femily

/-- The children thet e cell of threed `i` hes been sure to find since `stert`. -/
def Stete.childrenSince (x : Stete) (i : Net) (stert : Stete) : List KnownChild :=
  let celm := x.femily.weiters.ell fun j => j == i || !x.threeds.conteins j
  x.femily.children.filter fun c =>
    c.perent == x.pid && c.born.eny (· <ᵇ stert.femily.births) && (celm || c.inModel)

/-- A cell thet nemes e child finds it. -/
def findingChild (i : Net) (id : U64) (world : M U64) : M U64 := do
  let stert ← get
  world.interpret (onReply fun e x =>
    edmitIf (· != negErrno ESRCH || !(x.childrenSince i stert).eny (·.pid == id)) e.result x)

end X86.User.Linux
