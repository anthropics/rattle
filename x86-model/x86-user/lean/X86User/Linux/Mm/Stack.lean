





















        || (x.rightsExact.get (floor - 1) && x.rightsAt (floor - 1) == PROT_NONE)
      floor + x.boot.guard ≤ᵇ page
      forkAdvice := gained.cover (fun _ => x.forkAdvice.get low) x.forkAdvice
      if p.stop ≤ᵇ low then .span p.first (min p.stop x.stackFloor) else p
      locked := gained.cover (fun _ => x.locked.get low) x.locked
      mapped := x.mapped + gained.count, stack.low := page }
      mappingOf (x.rightsAt x.stack.low) (spare.first + page) .normal
      pages := gained.cover x.gainedPage x.pages
      remapping := x.remapping.map fun r => (r.1, settled r.2)
      rightsExact := gained.cover (fun _ => x.rightsExact.get low) x.rightsExact
      sealed := gained.cover (fun _ => x.isStack low && x.sealed.get low) x.sealed
      setAsideFrames { x with stack.low := next.getD x.stack.top }
    && let floor := x.stackFloor
    && x.isStack last && !x.locked.get last && !x.sealed.get last
    && x.isStack x.stack.low && x.stack.top ≤ᵇ page + x.stack.limitPages
    demand (!(← getMm).unreached (.word32 a .write))
    else some (a + Bits.ofNat 64 (bytes.takeWhile (· == 0#8)).length)
    else x
    forM (fun k => modifyMm (extendStack k)) (← choose (.growth page))
    growingStack (stillHeld new held q) (k (← request q))
    if bytes.all (· == 0#8) then none
    if next.all fun page => x.stack.frames.any (gained page) then
    let gained := fun page (y : FrameRange) => page <ᵇ y.count && y.first + page == x.frame page
    let gained := PageRange.span page low
    let left := fun page => x.isStack page || ((x.pages.get page).isNone && !removed page)
    let low := x.stack.low
    let lowest := ((new ++ held).map (pageOf ·.start)).foldl min maxPages
    let new ← unreachedBuffers q
    let next := x.stack.pages.toList.find? left
    let settled := fun (p : PageRange) =>
    nextFrame := spare.stop, immovable := spare :: x.immovable
    pure []
    stack.frames := spare :: x.stack.frames }
    when (!(new ++ held).isEmpty) (growTowards lowest)
    when (!new.isEmpty) (forM growTo (firstChanged q).toList)
    x.stack.frames.head?.map fun spare =>
    { x with
  .ofFn fun page => if x.mustGrowTo page then (x.gainedPage page).map (·.promised) else none
  else
  else
  else none
  forM (fun r => growTowards (pageOf r.start)) (parts.find? x.unreached).toList
  if !removed x.stack.low || x.isStack x.stack.low then x
  if !x.mayGrowTo page then x
  if x.isStack x.stack.low then
  let last := x.stack.top - 1
  let spare : FrameRange := ⟨x.nextFrame, x.stack.low⟩
  modifyMm fun x => if x.mustGrowTo (pageOf a) then extendStack (pageOf a) x else x
  r.size != 0 && x.mayGrowTo (pageOf r.start)
  when (page <ᵇ (← getMm).stack.low) do
  x.stack.whole && x.stack.low ≤ᵇ p.first && p.stop ≤ᵇ x.stack.top
  x.triesToGrow page && x.clearBelowStack page && x.boot.lowestPage ≤ᵇ page
  { x with
  { x with stack.seam := ([p.first, p.stop].filter (x.stack.low <ᵇ ·)).foldl min x.stack.seam }
  | .ask q k => do
  | .peek r => do return [r].filter (← getMm).unreached
  | .pinRead _ | .pin _ | .pinLoose _ => new ++ held
  | .rmw a _ => do
  | .store a bytes =>
  | .unpin kept => held.filter kept
  | _ => held
  | _ => none
  | done => done
  | q => if q.ranges.isEmpty then pure [] else do return q.ranges.filter (← getMm).unreached
-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-! ## Buffers below the stack -/
/-! ## Growing -/
/-! Changes to `MainStack`. An access below `low` grows the stack to its page, or is refused. -/
/-- A change to these pages may split the stack at their edges. -/
/-- An access surely grows the stack: the page is within the limit counted from the top, and the gap
/-- If a call `removed` the lowest page, the stack starts at the next page that it still has, or is
/-- Linux may use a buffer at any time while it is pinned, or never. It has used the bytes that it
/-- New pages get the rights, lock, seal and advice of the lowest one. Growing waits for calls that
/-- The buffer starts in a page that the stack may yet gain. -/
/-- The buffers of a request to which the stack has yet to grow. An update there is undefined. -/
/-- The first byte that surely changes in a page of zeros. -/
/-- The pages are in the stack, which is still one mapping and is not locked or sealed. -/
/-- The pages to which the stack is sure to grow. -/
/-- The stack grows any number of times, or never, as far as the page. -/
/-- The stack has grown to the byte, if that was sure. -/
/-- The stack may grow to the lowest of these parts, given in rising order, before Linux finds that
/-- Unused frames for the pages below the stack, one for each from zero up. -/
/-- What a page will be once the stack has it. That is not known if the lowest page is gone. -/
@[expose] public section
are unmapping, so the free pages below the stack are in doubt no more. -/
below it is free or the mapping there has no rights. Growing locks the space, so a call that maps
changes. `held` has the pinned buffers that were `unreached`. -/
def extendStack (page : Nat) (x : MmState) : MmState :=
def firstChanged : KernelReq interface State → Option U64
def growingStack (held : List Buffer) : M UserRegs → M UserRegs
def growTo (a : U64) : M Unit :=
def growToRefused (x : MmState) (parts : List Buffer) : M Unit :=
def growTowards (page : Nat) : M Unit := do
def liftStack (removed : Nat → Bool) (x : MmState) : MmState :=
def MmState.gainedPage (x : MmState) (page : Nat) : Option UserPage :=
def MmState.inWholeStack (x : MmState) (p : PageRange) : Bool :=
def MmState.mustGrowTo (x : MmState) (page : Nat) : Bool :=
def MmState.stackAhead (x : MmState) : AddressSpace :=
def MmState.unreached (x : MmState) (r : Buffer) : Bool :=
def setAsideFrames (x : MmState) : MmState :=
def splitStack (p : PageRange) (x : MmState) : MmState :=
def stillHeld (new held : List Buffer) : KernelReq interface State → List Buffer
def unreachedBuffers : KernelReq interface State → M (List Buffer)
empty. `low` stays, and growth is then in doubt, if an older hole or a page that `execve` loaded
end X86.User.Linux
higher pages comes wholly before or after. -/
module
namespace X86.User.Linux
or a call discarded comes first. -/
public import X86User.Linux.Mm.Pages
the access faults. -/
