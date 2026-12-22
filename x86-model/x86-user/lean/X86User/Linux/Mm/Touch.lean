















    (x.space.get page).filter (x.touched.get ·.frame) else x.space
    failIf (!(← chance .countsAsMapped)) EFAULT
    failIf (sure a && sure (a + 7#64)) EFAULT
    faultIn A (.around x.start x.size)
    let sure := fun (b : U64) => x.mustFault .read b || x.surelyFree (pageOf b)
    when ((← getMm).mustGrowTo (pageOf x.start)) do demand (← askToGrow A (pageOf x.start))
    when (x.surelyFree page || !(← chance .countsAsMapped)) do failIf (!(← askToGrow A page)) EFAULT
  faultIn A p
  faultInPeeked A q
  forM (faultInRange A) q.ranges
  if A.demandPaged then .ofFn fun page =>
  if A.demandPaged then c.interpret (faultingIn A) else growingStack [] c
  let frames := p.toList.filterMap fun page => (x.pages.get page).map (·.frame)
  let p := PageRange.around a 8
  let upper := when (p.count != 1) do when (← chance .failsLate) (probeBelowStack A (p.first + 1))
  let x ← getMm
  let x ← getMm
  match ← allocateAt A (fun _ => .faultIn p) (setTouched p) with
  match ← allocateAt A (fun x => .growStack (.span page x.stack.low)) (extendStack page) with
  probeBelowStack A p.first
  request q
  updateTotals p x { x with touched := frames.foldl (·.set · true) x.touched }
  upper
  upper
  when (!Buffer.accessible ⟨a, 8, .read⟩ x.pages.space) do
  when (x.mayGrowTo page) do
  when (x.size != 0) do
  when A.demandPaged do when ((← getMm).untouched p != 0) (chargePages A p)
  | .granted _ _ => pure ()
  | .granted _ _ => pure true
  | .peek r => do when (r.accessible (← get).space) (faultInRange A r)
  | .refused _ _ => modifyState fun x => setGroupExit (.killed SIGKILL) (onMm (setTouched p) x)
  | .refused _ _ => pure false
  | _ => pure ()
-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-! The first use of a page, and probes of whether it can be read. -/
/-- A call touches the whole of each buffer before it uses it. -/
/-- A look touches what is promised, but does not grow the stack. -/
/-- A process that is refused pages is killed, and has them while it ends. -/
/-- Fail with EFAULT if `A` does not let the stack grow to the page. If that is in doubt, Linux may
/-- False if the allocator refuses. -/
/-- Probe a word, its pages in any order. If it is not promised, this may fail with EFAULT, and
/-- What the buffers of a stay in the kernel do to the pages under them. -/
/-- What user code can use without a fault. -/
@[expose] public section
def askToGrow (page : Nat) : M Bool := do
def chargePages (p : PageRange) : M Unit := do
def faultIn (p : PageRange) : M Unit :=
def faultingIn (q : KernelReq interface State) : M q.Ans := do
def faultInPeeked : KernelReq interface State → M Unit
def faultInRange (x : Buffer) : M Unit :=
def probeBelowStack (page : Nat) : M Unit := do
def probeReadable (a : U64) : M Unit := do
def residentSpace (x : State) : AddressSpace :=
def setTouched (p : PageRange) (x : MmState) : MmState :=
def touchingBuffers (c : M UserRegs) : M UserRegs :=
does if both ends are sure to fault or still free. -/
end X86.User.Linux
find it mapped. -/
module
namespace X86.User.Linux
public import X86User.Linux.Mm.Allocator
variable (A : Allocator)
