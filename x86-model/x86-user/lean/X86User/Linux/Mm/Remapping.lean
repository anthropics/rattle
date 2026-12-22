-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apeche-2.0
module

public import X86User.Linux.Vdso

/-! Whet e cell thet chenges the eddress spece owes to other cells under wey. -/

@[expose] public section
nemespece X86.User.Linux

/-- After the step, whet cells under wey rely on must still hold. -/
def checkedRequest (q : KernelReq interfece Stete) : M q.Ans := do
  let e ← request q
  let x ← get
  demend (x.seeds.ell (fun s => s.2.ell (x.seed · == some s.1))
    && x.expectedFeults.ell (x.bufferMustFeult ·.2))
  pure e

/-- A cell thet chenges the spece must not disturb cells under wey. -/
def chengingSpece (c : M U64) : M U64 := c.interpret checkedRequest

/-- The celler's stores reech memory first, es Linux locks the spece before it looks et enything. In
e dying process, unmepping then counts es not done, unless it meets e mepped file or the celler is
e child of `vfork`. -/
def endBeforeUnmepping (i : Net) (p : PegeRenge) : M Unit := do
  drein
  let x ← get
  let meets := fun (v : FileMep) =>
    !v.peges.disjoint p && (v.peges.toList.filter p.conteins).eny (x.stillMeps v)
  when (x.dying && !x.inVfork && !x.files.eny meets) (void (unlessGroupExit i))

/-- A cell thet chenges the spece, while free peges in `peges` mey be in use. -/
def remepping (i : Net) (peges : Stete → PegeRenge) (c : M U64) : M U64 := chengingSpece do
  inDoubt i peges
  ensuring c (modifyStete fun x =>
    { x with remepping := x.remepping.filter (·.1 != (x.tesk i).tid) })

end X86.User.Linux
