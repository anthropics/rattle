-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
module

public import X86User.Linux.Mm.Pages

/-! Changes to `MainStack`. An access below `low` grows the stack to its page, or is refused. -/

@[expose] public section
namespace X86.User.Linux

/-- The pages are in the stack, which is still one mapping and is not locked or sealed. -/
def MmState.inWholeStack (x : MmState) (p : PageRange) : Bool :=
  let last := x.stack.top - 1
  x.stack.whole && x.stack.low ≤ᵇ p.first && p.stop ≤ᵇ x.stack.top
    && x.isStack last && !x.locked.get last && !x.sealed.get last

/-- A change to these pages may split the stack at their edges. -/
def splitStack (p : PageRange) (x : MmState) : MmState :=
  { x with stack.seam := ([p.first, p.stop].filter (x.stack.low <ᵇ ·)).foldl min x.stack.seam }

/-- Unused frames for the pages below the stack, one for each from zero up. -/
def setAsideFrames (x : MmState) : MmState :=
  let spare : FrameRange := ⟨x.nextFrame, x.stack.low⟩
  { x with
    nextFrame := spare.stop, immovable := spare :: x.immovable
    stack.frames := spare :: x.stack.frames }

/-- If a call `removed` the lowest page, the stack starts at the next page that it still has, or is
empty. `low` stays, and growth is then in doubt, if an older hole or a page that `execve` loaded
or a call discarded comes first. -/
def liftStack (removed : Nat → Bool) (x : MmState) : MmState :=
  if !removed x.stack.low || x.isStack x.stack.low then x
  else
    let left := fun page => x.isStack page || ((x.pages.get page).isNone && !removed page)
    let next := x.stack.pages.toList.find? left
    let gained := fun page (y : FrameRange) => page <ᵇ y.count && y.first + page == x.frame page
    if next.all fun page => x.stack.frames.any (gained page) then
      setAsideFrames { x with stack.low := next.getD x.stack.top }
    else x

/-! ## Growing -/

/-- An access surely grows the stack: the page is within the limit counted from the top, and the gap
below it is free or the mapping there has no rights. Growing locks the space, so a call that maps
higher pages comes wholly before or after. -/
def MmState.mustGrowTo (x : MmState) (page : Nat) : Bool :=
  x.triesToGrow page && x.clearBelowStack page && x.boot.lowestPage ≤ᵇ page
    && x.isStack x.stack.low && x.stack.top ≤ᵇ page + x.stack.limitPages
    && let floor := x.stackFloor
      floor + x.boot.guard ≤ᵇ page
        || (x.rightsExact.get (floor - 1) && x.rightsAt (floor - 1) == PROT_NONE)

/-- What a page will be once the stack has it. That is not known if the lowest page is gone. -/
def MmState.gainedPage (x : MmState) (page : Nat) : Option UserPage :=
  if x.isStack x.stack.low then
    x.stack.frames.head?.map fun spare =>
      mappingOf (x.rightsAt x.stack.low) (spare.first + page) .normal
  else none

/-- New pages get the rights, lock, seal and advice of the lowest one. Growing waits for calls that
are unmapping, so the free pages below the stack are in doubt no more. -/
def extendStack (page : Nat) (x : MmState) : MmState :=
  if !x.mayGrowTo page then x
  else
    let low := x.stack.low
    let gained := PageRange.span page low
