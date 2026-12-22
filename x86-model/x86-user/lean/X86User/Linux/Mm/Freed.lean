















      (if stack then [fresh] else sealed.map fun k => ⟨x.nextFrame + k, 1⟩) ++ x.immovable
      setPageState p [.lazyFree] .normal (zeroPages p x)
      { x with borrowed := x.borrowed.set page false }
    && x.allPages p (·.all (!barred.contains ·.state)))
    (c : M α) : M α :=
    (modifyMm fun x => if x.lazyFree page then zeroPages p x else x)
    (page (p.first + k)).any (·.frame == x.nextFrame + k) && !x.anonymousAt (p.first + k)
    else x)
    else { m with frame := x.nextFrame + i - p.first }
    forM (returnFreed written) freed
    forM borrowFreed freed
    if (x.pages.space.lingering page).isSome then
    if files.any (x.stillMaps · i) || x.asLoaded i then m
    immovable :=
    let a ← c
    let sure := if (← get).dying then [] else filled a
    let written := fun page => sure.any fun r => (pagesUnder r).contains page
    nextFrame := x.nextFrame + p.count, mapped := x.mapped
    pure a
    request (.unpin fun r => (x.freedUnder r).all written)
    setPageState ⟨page, 1⟩ [.normal] (if written page then .normal else .lazyFree)
    stack.frames := if stack then afterFirst fresh x.stack.frames else x.stack.frames }
  (List.range' (pagesUnder r).first (min (pagesUnder r).count transferPages)).filter x.lazyFree
  (x.pages.get page).any fun m => m.writable && !m.executable && m.state == .lazyFree
  advising ⟨page, 1⟩ [] fun x =>
  demand ((x.anonymousOrFree p || x.unsealedStack p)
  else do
  if freed.isEmpty then c
  let files := x.files.filter (x.stillMapsIn p)
  let freed := room.flatMap x.freedUnder
  let fresh : FrameRange := ⟨x.nextFrame, p.count⟩
  let p : PageRange := ⟨page, 1⟩
  let p : PageRange := ⟨page, 1⟩
  let page := fun i => (x.pages.get i).map fun m =>
  let sealed := (List.range p.count).filter fun k =>
  let stack := x.stackOrFree p
  let x ← getModifyMm f
  modifyMm fun x => if x.lazyFree page then setPageState p [.lazyFree] .normal x else x
  modifyMm fun x => { x with borrowed := x.borrowed.set page true }
  pin (inBytes page) pageBytes
  reuseFreed page
  when (← chance .lazyFreeReclaimed)
  when (← chance .lazyFreeReclaimed) (modifyMm fun x =>
  { updatePages p (fun i _ => page i) x with
  | [] => []
  | first :: rest => first :: fresh :: rest
-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-! Pages given up by `MADV_FREE`, and what other advice shares with them. -/
/-- A change to pages that must be anonymous or unsealed stack, in none of these states. It skips
/-- A freed page that is written has kept its bytes, or holds zeros. -/
/-- A page that lingers may turn to zeros. -/
/-- Freed, writable and not executable. -/
/-- Fresh zero pages, but for those of files. Seals stay, and stack remains stack. -/
/-- Run `c` over `room`. Pages outside `filled` stay freed. -/
/-- The freed pages under the part of a buffer that a call can use. -/
@[expose] public section
`surelyFree` ones. -/
def advising (p : PageRange) (barred : List PageState) (f : MmState → MmState) : M Unit := do
def afterFirst (fresh : FrameRange) : List FrameRange → List FrameRange
def borrowFreed (page : Nat) : M Unit := do
def dropLazyFree (page : Nat) : M Unit := do
def fillingFreed {α : Type} (x : MmState) (room : List Buffer) (filled : α → List Buffer)
def MmState.freedUnder (x : MmState) (r : Buffer) : List Nat :=
def MmState.lazyFree (x : MmState) (page : Nat) : Bool :=
def MmState.unsealedStack (x : MmState) (p : PageRange) : Bool := x.stackOrFree p && !x.sealedIn p
def pagesUnder (r : Buffer) : PageRange := if r.size == 0 then nowhere else .around r.start r.size
def returnFreed (written : Nat → Bool) (page : Nat) : M Unit :=
def reuseFreed (page : Nat) : M Unit := do
def zeroPages (p : PageRange) (x : MmState) : MmState :=
end X86.User.Linux
module
namespace X86.User.Linux
public import X86User.Linux.Mm.FileMap
