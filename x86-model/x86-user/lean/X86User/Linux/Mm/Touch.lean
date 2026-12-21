-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
module

public import X86User.Linux.Mm.Allocator

/-! The first use of a page, and probes of whether it can be read. -/

@[expose] public section
namespace X86.User.Linux

def setTouched (p : PageRange) (x : MmState) : MmState :=
  let frames := p.toList.filterMap fun page => (x.pages.get page).map (·.frame)
  updateTotals p x { x with touched := frames.foldl (·.set · true) x.touched }

variable (A : Allocator)

/-- False if the allocator refuses. -/
def askToGrow (page : Nat) : M Bool := do
  match ← allocateAt A (fun x => .growStack (.span page x.stack.low)) (extendStack page) with
  | .granted _ _ => pure true
  | .refused _ _ => pure false

/-- A process that is refused pages is killed, and has them while it ends. -/
def chargePages (p : PageRange) : M Unit := do
  match ← allocateAt A (fun _ => .faultIn p) (setTouched p) with
  | .granted _ _ => pure ()
  | .refused _ _ => modifyState fun x => setGroupExit (.killed SIGKILL) (onMm (setTouched p) x)

def faultIn (p : PageRange) : M Unit :=
  when A.demandPaged do when ((← getMm).untouched p != 0) (chargePages A p)

/-- Fail with EFAULT if `A` does not let the stack grow to the page. If that is in doubt, Linux may
find it mapped. -/
def probeBelowStack (page : Nat) : M Unit := do
  let x ← getMm
  when (x.mayGrowTo page) do
    when (x.surelyFree page || !(← chance .countsAsMapped)) do failIf (!(← askToGrow A page)) EFAULT

/-- Probe a word, its pages in any order. If it is not promised, this may fail with EFAULT, and
