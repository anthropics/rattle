






























      (x.pages.get page).all fun m => m.frame != frame || (!m.executable && x.rightsExact.get page)
    !x.rightsExact.get view && (x.pages.get view).any fun m => !m.readable && m.frame == own.frame
    && (x.pages.get page).any (frame == some ·.frame)
    && x.files.all fun v => v.pages.toList.all fun page =>
    (x : MmState) : MmState :=
    (x.files.filter (·.file == v.file)).map fun w => w.pages.first + v.filePage page - w.offset
    drain
    editPages v.pages fun page m => { m with state := newState v page m.state }
    else v.frameOf v.file (v.filePage page)
    files := x.files.filter (!gone.contains ·.number) }
    if old.settled == .normal && written v source then .lost else old
    immovable := x.immovable.filter (!frames.contains ·.first)
    invalidatePrivateMaps (onMm (fun z => change (noteWritable (z.stillMapsIn p) z)) y)
    let reply ← askWorld (.releaseMappings gone) (fun _ => true) (·.dying)
    some (v.frame + (source - v.offset))
    v.number <ᵇ x.nextMapping || v.tracksFile || !v.pages.toList.any changed)
    when reply.isSome (modifyState (forgetFileMaps gone))
  !p.disjoint v.pages && p.toList.any (x.stillMaps v)
  (x.files.filter chosen).foldr step x
  (x.files.filter fun v => v.shared && v.pages.contains page).flatMap fun v =>
  (x.pageCache.filterMap (·.frameOf file source)).getLast?
  (x.pages.get page).any fun own => (page :: x.viewsOf page).any fun view =>
  demand ((← getMm).files.all fun v =>
  demandCopiesStay (.of a size)
  else none
  found.map fun v => (v.file, v.offset * pageBytes + a - v.frame * pageBytes)
  if v.file == file && PageRange.contains ⟨v.offset, v.pages.count⟩ source then
  let a ← c
  let changed := fun page => p.contains page && (x.pages.get page).any (·.state == .lost)
  let chosen := fun v => !v.shared && (List.range' v.offset v.pages.count).any (written v)
  let found := x.pageCache.find? (·.frames.contains (a / pageBytes))
  let frame := if v.shared then x.pageCacheFrame v.file (v.filePage page)
  let frames := (x.files.filter (gone.contains ·.number)).map (·.frame)
  let gone := (x.files.filter (x.endsIn old)).map (·.number)
  let lose := fun v source (old : PageState) =>
  let newState := fun v page old => if x.stillMaps v page then new v (v.filePage page) old else old
  let opened := x.files.filter fun v => v.shared && v.neverWritable && x.stillMapsIn p v
  let step := fun v =>
  let written := fun (v : FileMap) source => writers.any fun w => (w.frameOf v.file source).isSome
  let x ← getMm
  let x ← getModifyState fun y =>
  noteWritable chosen (setFilePageStates chosen lose x)
  onEachVm (losePrivatePages (x.allFiles.filter (·.writesThrough))) x
  pruneCache { x with
  pure a
  v.pages.contains page && x.lastMapping.get page == v.number
  when (!gone.isEmpty) do
  when (!opened.isEmpty) (notify (.mappingsWritable (opened.map (·.number))))
  x.shared.get frame && x.spaceThreads.contains thread
  x.stillMapsIn old v && v.pages.toList.all fun page => old.contains page || !x.stillMaps v page
  { x with files := x.files.map fun v => { v with neverWritable := v.neverWritable && !chosen v } }
  { x with pageCache := x.pageCache.filter fun v => x.allFiles.any (·.file == v.file) }
-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-! Mapped files. Shared mappings of a page have one frame, in all spaces, where the world makes its
/-- A private page is promised no more if one of `writers` maps that page of its file. -/
/-- Have the world let go of the mappings that ended when `old` was removed from `x`. -/
/-- It may change the file. -/
/-- Its pages are not copies. -/
/-- Linux may be copying a page of `p` from its file, so none that has changed may be read again
/-- Linux may bring in the pages that a call has mapped, once it has unlocked the space. -/
/-- New states for these mappings, given the page of the file and the old state. -/
/-- Processors may still fetch from the page's frame through a page that has no rights in the model
/-- Shared mappings use the frame of the first one. -/
/-- Something is left of the mapping, and only in `old`. -/
/-- The file and offset behind a shared byte. -/
/-- The file of mapping `number` is mapped anew, from the page at `a`. -/
/-- The files in `p` count as writable from the step that makes the `change`. -/
/-- The frame into which it read a page of a file. -/
/-- The frame is shared, and the thread is in the space, which surely cannot run code from it. -/
/-- The last to let go of a file drops its pages. -/
/-- The page still belongs to the mapping. -/
/-- Where the mappings of the same file would show a shared page. -/
@[expose] public section
abbrev FileMap.frames (v : FileMap) : FrameRange := ⟨v.frame, v.pages.count⟩
abbrev MmState.showsFile (x : MmState) (page : Nat) : Bool := x.files.any (x.stillMaps · page)
abbrev Notice.mapsAnew (number : Nat) (a size : U64) : Notice := .growing number a 0#64 size
but may have them in Linux, as after a failed call. -/
def demandCopiesStay (p : PageRange) : M Unit := do
def FileMap.filePage (v : FileMap) (page : Nat) : Nat := v.offset + (page - v.pages.first)
def FileMap.frameOf (v : FileMap) (file : U64) (source : Nat) : Option Nat :=
def FileMap.tracksFile (v : FileMap) : Bool := v.shared || v.neverWritable
def FileMap.writesThrough (v : FileMap) : Bool := v.shared && !v.neverWritable
def forgetFileMaps (gone : List Nat) (x : State) : State :=
def Frames.fileOffsetAt (x : Frames) (a : PAddr) : Option (U64 × Nat) :=
def Frames.pageCacheFrame (x : Frames) (file : U64) (source : Nat) : Option Nat :=
def invalidatePrivateMaps (x : State) : State :=
def losePrivatePages (writers : List FileMap) (x : MmState) : MmState :=
def makeWritable (p : PageRange) (change : MmState → MmState) : M Unit := do
def MmState.endsIn (x : MmState) (old : PageRange) (v : FileMap) : Bool :=
def MmState.mayStillRun (x : MmState) (page : Nat) : Bool :=
def MmState.stillMaps (x : MmState) (v : FileMap) (page : Nat) : Bool :=
def MmState.stillMapsIn (x : MmState) (p : PageRange) (v : FileMap) : Bool :=
def MmState.viewsOf (x : MmState) (page : Nat) : List Nat :=
def MmState.writesFiles (x : MmState) : Bool := x.files.any (·.writesThrough)
def noteWritable (chosen : FileMap → Bool) (x : MmState) : MmState :=
def populating (size : U64) (c : M U64) : M U64 := do
def pruneCache (x : State) : State :=
def releaseFileMaps (x : MmState) (old : PageRange) : M Unit :=
def setFilePageStates (chosen : FileMap → Bool) (new : FileMap → Nat → PageState → PageState)
def State.allFiles (x : State) : List FileMap := x.spaces.flatMap (·.vm.files)
def State.cannotRun (x : State) (thread frame : Nat) : Bool :=
end X86.User.Linux
meanwhile. What can run beside the call can run between these two looks. -/
module
namespace X86.User.Linux
own accesses. -/
public import X86User.Linux.Mm.Pages
