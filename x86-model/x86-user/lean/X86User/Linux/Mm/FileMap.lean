-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
module

public import X86User.Linux.Mm.Pages

/-! Mapped files. Shared mappings of a page have one frame, in all spaces, where the world makes its
own accesses. -/

@[expose] public section
namespace X86.User.Linux

abbrev FileMap.frames (v : FileMap) : FrameRange := ⟨v.frame, v.pages.count⟩

/-- It may change the file. -/
def FileMap.writesThrough (v : FileMap) : Bool := v.shared && !v.neverWritable

/-- Its pages are not copies. -/
def FileMap.tracksFile (v : FileMap) : Bool := v.shared || v.neverWritable

def MmState.writesFiles (x : MmState) : Bool := x.files.any (·.writesThrough)

/-- The frame into which it read a page of a file. -/
def FileMap.frameOf (v : FileMap) (file : U64) (source : Nat) : Option Nat :=
  if v.file == file && PageRange.contains ⟨v.offset, v.pages.count⟩ source then
    some (v.frame + (source - v.offset))
  else none

/-- Shared mappings use the frame of the first one. -/
def Frames.pageCacheFrame (x : Frames) (file : U64) (source : Nat) : Option Nat :=
  (x.pageCache.filterMap (·.frameOf file source)).getLast?

/-- The file and offset behind a shared byte. -/
def Frames.fileOffsetAt (x : Frames) (a : PAddr) : Option (U64 × Nat) :=
  let found := x.pageCache.find? (·.frames.contains (a / pageBytes))
  found.map fun v => (v.file, v.offset * pageBytes + a - v.frame * pageBytes)

def FileMap.filePage (v : FileMap) (page : Nat) : Nat := v.offset + (page - v.pages.first)

/-- The page still belongs to the mapping. -/
def MmState.stillMaps (x : MmState) (v : FileMap) (page : Nat) : Bool :=
  let frame := if v.shared then x.pageCacheFrame v.file (v.filePage page)
    else v.frameOf v.file (v.filePage page)
  v.pages.contains page && x.lastMapping.get page == v.number
    && (x.pages.get page).any (frame == some ·.frame)

abbrev MmState.showsFile (x : MmState) (page : Nat) : Bool := x.files.any (x.stillMaps · page)

def MmState.stillMapsIn (x : MmState) (p : PageRange) (v : FileMap) : Bool :=
  !p.disjoint v.pages && p.toList.any (x.stillMaps v)

/-- Something is left of the mapping, and only in `old`. -/
def MmState.endsIn (x : MmState) (old : PageRange) (v : FileMap) : Bool :=
  x.stillMapsIn old v && v.pages.toList.all fun page => old.contains page || !x.stillMaps v page

/-- The frame is shared, and the thread is in the space, which surely cannot run code from it. -/
def State.cannotRun (x : State) (thread frame : Nat) : Bool :=
  x.shared.get frame && x.spaceThreads.contains thread
    && x.files.all fun v => v.pages.toList.all fun page =>
      (x.pages.get page).all fun m => m.frame != frame || (!m.executable && x.rightsExact.get page)

/-- Where the mappings of the same file would show a shared page. -/
def MmState.viewsOf (x : MmState) (page : Nat) : List Nat :=
  (x.files.filter fun v => v.shared && v.pages.contains page).flatMap fun v =>
    (x.files.filter (·.file == v.file)).map fun w => w.pages.first + v.filePage page - w.offset

/-- Processors may still fetch from the page's frame through a page that has no rights in the model
but may have them in Linux, as after a failed call. -/
def MmState.mayStillRun (x : MmState) (page : Nat) : Bool :=
  (x.pages.get page).any fun own => (page :: x.viewsOf page).any fun view =>
