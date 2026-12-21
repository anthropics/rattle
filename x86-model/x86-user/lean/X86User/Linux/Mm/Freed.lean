-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
module

public import X86User.Linux.Mm.FileMap

/-! Pages given up by `MADV_FREE`, and what other advice shares with them. -/

@[expose] public section
namespace X86.User.Linux

def afterFirst (fresh : FrameRange) : List FrameRange → List FrameRange
  | [] => []
  | first :: rest => first :: fresh :: rest

/-- Fresh zero pages, but for those of files. Seals stay, and stack remains stack. -/
def zeroPages (p : PageRange) (x : MmState) : MmState :=
  let files := x.files.filter (x.stillMapsIn p)
  let page := fun i => (x.pages.get i).map fun m =>
    if files.any (x.stillMaps · i) || x.asLoaded i then m
    else { m with frame := x.nextFrame + i - p.first }
  let sealed := (List.range p.count).filter fun k =>
    (page (p.first + k)).any (·.frame == x.nextFrame + k) && !x.anonymousAt (p.first + k)
  let fresh : FrameRange := ⟨x.nextFrame, p.count⟩
  let stack := x.stackOrFree p
  { updatePages p (fun i _ => page i) x with
    nextFrame := x.nextFrame + p.count, mapped := x.mapped
    immovable :=
      (if stack then [fresh] else sealed.map fun k => ⟨x.nextFrame + k, 1⟩) ++ x.immovable
    stack.frames := if stack then afterFirst fresh x.stack.frames else x.stack.frames }

def MmState.unsealedStack (x : MmState) (p : PageRange) : Bool := x.stackOrFree p && !x.sealedIn p

/-- A change to pages that must be anonymous or unsealed stack, in none of these states. It skips
`surelyFree` ones. -/
def advising (p : PageRange) (barred : List PageState) (f : MmState → MmState) : M Unit := do
  let x ← getModifyMm f
  demand ((x.anonymousOrFree p || x.unsealedStack p)
    && x.allPages p (·.all (!barred.contains ·.state)))

/-- Freed, writable and not executable. -/
def MmState.lazyFree (x : MmState) (page : Nat) : Bool :=
  (x.pages.get page).any fun m => m.writable && !m.executable && m.state == .lazyFree

/-- A freed page that is written has kept its bytes, or holds zeros. -/
