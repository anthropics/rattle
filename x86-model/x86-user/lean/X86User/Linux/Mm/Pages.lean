-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
module

public import X86User.Linux.Mm.PageRange
public import X86User.Linux.Monad

/-! Tests on the address space, and changes to it. -/

@[expose] public section
namespace X86.User.Linux

/-- Too large for the space below `taskSize`. -/
def tooLarge (size : U64) : Bool := taskSize - pageBytes <ᵇ size.toNat

def State.spacePages (x : State) : Nat := if x.boot.la57 then maxPages else userPages

def State.inSpace (x : State) (p : PageRange) : Bool :=
  p.valid && p.stop <ᵇ x.spacePages

def State.isUserAddress (x : State) (a : U64) : Bool := pageOf a + 1 <ᵇ x.spacePages

/-- The end of user memory (`TASK_SIZE_MAX`). -/
def State.userEnd (x : State) : Nat := (x.spacePages - 1) * pageBytes

abbrev demandUserAddress (a : U64) : M Unit :=
  when (!(a.toNat <ᵇ taskSize)) do demand ((← get).isUserAddress a)

def State.isPageRange (x : State) (a size : U64) : Bool :=
  a.field 0 12 == 0 && size != 0#64 && x.inSpace (.of a size)

/-- The pages start past 47 bits, and five-level paging is on. -/
def State.isHigh (x : State) (p : PageRange) : Bool := x.boot.la57 && userPages ≤ᵇ p.first

/-- Linux places pages past 47 bits only if they are asked for there. -/
def State.roomFor (x : State) (asked : PageRange) : PageRange :=
  if x.isHigh asked then everywhere else anywhere

/-- The part below the end of user memory. -/
def State.clip (x : State) (p : PageRange) : PageRange :=
  ⟨p.first, min p.count (x.spacePages - 1 - p.first)⟩

/-- A call on whole pages. With none it does nothing, and past the end it meets a hole. -/
def onPages (a size : U64) (c : PageRange → M Unit) : M Unit := do
  let p := PageRange.of a size
  failIf (misaligned a || p.wraps) EINVAL
  let inside := (← get).clip p
  when (inside.count != 0) (c inside)
  failIf (inside.count != p.count) ENOMEM

/-- A change must spare the vDSO. -/
def spareVdso (p : PageRange) : M Unit := do demand (p.disjoint (← get).vdso)

/-- Until the call of thread `i` ends (`remapping`), free pages here may be in use, up to the end of
the space. -/
def inDoubt (i : Nat) (pages : State → PageRange) : M Unit :=
  modifyState fun x => { x with remapping := ((x.task i).tid, x.clip (pages x)) :: x.remapping }

def MmState.allPages (x : MmState) (p : PageRange) (test : Option UserPage → Bool) : Bool :=
  p.valid && p.toList.all fun page => test (x.pages.get page)

def MmState.frame (x : MmState) (page : Nat) : Nat := ((x.pages.get page).map (·.frame)).getD 0

/-- The frame was loaded, or gained by the stack. -/
def MmState.loadedOrGained (x : MmState) (frame : Nat) : Bool :=
  (x.initialFrames :: x.stack.frames).any (·.contains frame)

/-- Mapped since the start, outside `bss` and what the stack gained. -/
def MmState.mappedSinceExec (x : MmState) (page : Nat) : Bool :=
  (x.pages.get page).any (!x.loadedOrGained ·.frame) && !x.bss.any (·.contains page)

/-- The first or last of these bytes is shared with a file. -/
def MmState.sharedAt (x : MmState) (a size : Nat) : Bool :=
  [a, a + size - 1].any fun b => (x.pages.get (b / pageBytes)).any (x.shared.get ·.frame)

/-- Touched and private. -/
def MmState.isResident (x : MmState) (page : Nat) : Bool :=
  (x.pages.get page).any fun m => x.touched.get m.frame && !x.shared.get m.frame

/-- Some page is mapped to one of these frames. -/
def MmState.mapsAny (x : MmState) (p : PageRange) (frames : Nat → Bool) : Bool :=
  p.toList.any fun page => (x.pages.get page).any (frames ·.frame)

def MmState.isImmovable (x : MmState) (frame : Nat) : Bool :=
  x.shared.get frame || x.immovable.any (·.contains frame)

/-- All are mapped, none to a shared or `immovable` frame. -/
def MmState.movable (x : MmState) (p : PageRange) : Bool :=
  x.allPages p Option.isSome && !x.mapsAny p x.isImmovable

/-- The page is movable, or still as loaded in `bss`, with no later entry in `immovable`. -/
def MmState.anonymousAt (x : MmState) (page : Nat) : Bool :=
  (x.pages.get page).any fun m => !x.isImmovable m.frame
    || (x.initialFrames.contains m.frame && x.bss.any (·.contains page)
      && x.immovable.countP (·.contains m.frame) == 1)

def MmState.anonymous (x : MmState) (p : PageRange) : Bool :=
  p.valid && p.toList.all x.anonymousAt

/-- Anonymous pages that are not executable, and stay so with the rights `prot`. There are
none if `hasFreed`, since the model may then start an instruction again where Linux need not. -/
def MmState.staysData (x : MmState) (p : PageRange) (prot : U64) : Bool :=
  !x.hasFreed && !has prot PROT_EXEC && x.anonymous p && x.allPages p (·.all (!·.executable))

abbrev MainStack.pages (s : MainStack) : PageRange := .span s.low s.top

/-- The page still belongs to the stack. -/
def MmState.isStack (x : MmState) (page : Nat) : Bool :=
  x.stack.pages.contains page && (x.pages.get page).any (x.loadedOrGained ·.frame)

/-- The page still has what was loaded from a file, or is part of the vDSO. -/
def MmState.asLoaded (x : MmState) (page : Nat) : Bool :=
  (x.pages.get page).any (x.initialFrames.contains ·.frame)
    && !(x.stack.pages :: x.bss).any (·.contains page)

def MmState.stackInWay (x : MmState) (p : PageRange) : Bool :=
  p.contains x.stack.low && x.isStack x.stack.low

/-- Free, and outside the stack and `maybeMapped`. A hole in the stack may have been filled from
above. -/
def MmState.surelyUnmapped (x : MmState) (page : Nat) : Bool :=
  (x.pages.get page).isNone && page <ᵇ maxPages
    && !(x.stack.pages :: x.maybeMapped).any (·.contains page)

/-- Free pages are also in doubt while a thread maps or unmaps them. -/
def MmState.surelyFree (x : MmState) (page : Nat) : Bool :=
  x.surelyUnmapped page && !x.remapping.any (·.2.contains page)

def MmState.anonymousOrFree (x : MmState) (p : PageRange) : Bool :=
  p.toList.all fun page => x.anonymousAt page || x.surelyFree page

def MmState.stackOrFree (x : MmState) (p : PageRange) : Bool :=
  p.toList.all fun page => x.isStack page || x.surelyFree page

def MmState.mayBeLocked (x : MmState) (page : Nat) : Bool :=
  if (x.pages.get page).isSome then x.locked.get page else !x.surelyFree page

/-- What others cannot change before a call that unlocks the space on its way reaches it. -/
def State.steady (x : State) (p : PageRange) : PageRange :=
  if x.singleThreaded then p else ⟨p.first, min p.count 1⟩

/-- Fail with ENOMEM if a page of `steady` is surely free, and perhaps if any of `p` is free. -/
def failAtHole (x : MmState) (p steady : PageRange) : M Unit :=
  when (p.toList.any fun page => (x.pages.get page).isNone) do
    failIf (steady.toList.any x.surelyFree || !(← chance .countsAsMapped)) ENOMEM

def MmState.sealedIn (x : MmState) (p : PageRange) : Bool := p.toList.any x.sealed.get

/-- The usual error of a call that cannot change these pages. -/
def MmState.changeError (x : MmState) (p : PageRange) : Errno :=
  if x.sealedIn p then EPERM else ENOMEM

/-- The page after the highest mapping below the stack. -/
def MmState.stackFloor (x : MmState) : Nat :=
  let higher := fun floor q =>
    if floor ≤ᵇ q && q <ᵇ x.stack.low && (x.pages.get q).isSome then q + 1 else floor
  ((x.stack.low - 1) :: x.runEnds).foldl higher 0

/-- No page is `maybeMapped` from `guard` pages below this one up to the stack. -/
def MmState.clearBelowStack (x : MmState) (page : Nat) : Bool :=
  x.maybeMapped.all (·.disjoint (.span (page - x.boot.guard) x.stack.low))

