






















        (markImmovable gained (setPageState gained [.normal] .lost (closed y))))
        else { unmap p y with maybeMapped := p :: q :: y.maybeMapped }))
      (if p.count <ᵇ q.count then restoreProt q old y
      (inBytes (v.filePage (last + 1))) v.shared (zeros := false) (segment := false)
      (setForkAdvice gained (fun _ => y.forkAdvice.get p.first)
    && !(fixed && (PageRange.of to size).contains page) && !(x.forkAdvice.get page).dontFork)
    && p.toList.all fun page => found.any (x.stillMaps · page)
    (failAmong EFAULT (if has flags MREMAP_MAYMOVE then [EINVAL, ENOMEM] else [EINVAL]))
    (segment := false) failAny
    (settle A (fun _ => .map cause moved nowhere new room) choice x).pages.getD nowhere
    demand (hasFlags flags 0#64 MREMAP_MAYMOVE)
    demand (to == 0#64 || x.isPageRange to newSize)
    demand (x.isPageRange to newSize)
    demandMovable p x
    demandMovable p x
    demandMovable p x
    else (x.pages.get p.first).map fun m => { m with frame := x.nextFrame + i, state := .normal }
    else setLocked gained (y.locked.get p.first)
    failAmong ENOMEM remapErrors
    failIf (y.inWholeStack p && !tooLarge newSize) ENOMEM
    failRefused ENOMEM remapErrors error
    failRefused ENOMEM remapErrors error
    files := x.files.map fun v => if x.stillMapsIn p v then moved v else v
    fun (y : MmState) => demand (y.wholeFiles p && y.stillMaps v last && y.rightsExact.get last)
    fun y => if keeps then moveContents p q y else movePages p q y with
    if (x.pages.get p.first).isNone then { y with maybeMapped := gained :: y.maybeMapped }
    if i <ᵇ p.count then x.pages.get (p.first + i)
    lastMapping := q.set (fun page => x.lastMapping.get (page - q.first + p.first)) x.lastMapping }
    let gone := if first then q else nowhere
    let prot := (← orUnmodelled (y.pages.get last)).rights
    let x ← getModifyMm fun y => liftStack gone.contains (unmap gone
    locked := x.locksWith q fun page => x.locked.get (source page) }
    modifyMm (setPageState p [.inTransition] .normal)
    moveAndKeep A cause p (.of to newSize) (x.roomFor (.of to size))
    moveFixed A cause (has flags MREMAP_DONTUNMAP) p (.of to newSize)
    nextFrame := x.nextFrame + q.count
    notify (.mapped none)
    populateFromFile (inBytes (q.first + p.count)) gained prot v.file
    pure q.address
    pure q.address
    pure q.address
    pure q.address
    resize A cause room p stay
    tryPlace A cause i (some (x.roomFor (.of to size))) nowhere (.of to size)
    tryPlace A cause i room p stay
    when (!first) (unmapPrefix q)
    when (reach.count <ᵇ stay.count) (failAmong EINVAL remapErrors)
    when first (releaseFileMaps x q)
    when keeps (modifyMm (setPageState p [.inTransition] .normal))
    whole y
    { m with frame := y.nextFrame + page - p.first, state := m.state.leftBehind }
    { updatePages p (fun page _ => left page) y with nextFrame := y.nextFrame + p.count }
    { v with pages := ⟨v.pages.first - p.first + q.first, v.pages.count⟩ }
    { y with lastMapping := q.set (fun _ => y.nextMapping) y.lastMapping }
  demand (!x.stack.pages.contains p.first || (x.pages.get gained.first).isSome)
  demand (gained.count != 0 || now.inSpace p)
  demand (hasFlags flags MREMAP_MAYMOVE MREMAP_FIXED && x.rightsExact.get page
  demand (x.isPageRange a size)
  demandMovable p (← getMm)
  demandMovable p (← getMm)
  demandMovable p old
  else
  else if flags == MREMAP_MAYMOVE ||| MREMAP_DONTUNMAP then
  else if p.count <ᵇ stay.count then growFile A cause room p stay
  else if size == 0#64 then duplicateShared A cause a newSize flags to
  else mremapRange A cause i a size newSize flags to
  else shrinkFile A cause stay (p.drop stay.count)
  failIf (!p.disjoint q || (keeps && p.count != q.count)) EINVAL
  failIf (misaligned a || newSize == 0#64) EINVAL
  failIf (p.count != hint.count || !p.disjoint hint) EINVAL
  found.all (fun v => p.contains v.pages.first && x.endsIn p v)
  grantOrFail A (.unmap cause tail) ENOMEM remapErrors (unmap tail)
  if !x.files.any (x.stillMapsIn p) then resizeAnonymous A cause room p stay
  if flags == 0#64 && size.ult newSize && stays then growInPlace A cause x a newSize p gained
  if hasFlags flags (MREMAP_MAYMOVE ||| MREMAP_FIXED) MREMAP_DONTUNMAP then
  inDoubt i fun x =>
  let choice ← choose (.verdict new.first new.count (room.map (·.stop)))
  let clear := x.inSpace stay && !x.stackInWay (stay.drop p.count)
  let closed := fun (y : MmState) => restrictProt gained PROT_NONE (mapFresh gained PROT_NONE y)
  let extend := fun (y : MmState) =>
  let first := (← chance .targetFirst) && !old.sealedIn q
  let fixed := has flags MREMAP_FIXED
  let found := x.files.filter (x.stillMapsIn p)
  let gained : PageRange := ⟨p.stop, pagesFor newSize.toNat - p.count⟩
  let gained := inBytes (stay.count - p.count)
  let kind := MAP_SHARED ||| flagIf fixed MAP_FIXED ||| flagIf (x.locked.get page) MAP_LOCKED
  let last := p.stop - 1
  let leave := fun (y : MmState) =>
  let left := fun page => (x.pages.get page).map fun m =>
  let left := setRightsExact q (fun page => x.rightsExact.get (source page)) (unmap p x)
  let marked := setForkAdvice q (fun page => x.forkAdvice.get (source page)) left
  let moved := fun (v : FileMap) =>
  let moved := fun i =>
  let now ← get
  let old ← getModifyMm (restrictProt q PROT_NONE)
  let p := PageRange.of a size
  let p := PageRange.of a size
  let page := pageOf a
  let prot := (← orUnmodelled (x.pages.get page)).rights
  let reach := PageRange.span 1 (max anywhere.stop (if clear then stay.stop else 0))
  let room := if has flags MREMAP_MAYMOVE && p.count <ᵇ stay.count then some reach else none
  let source := fun page => if page <ᵇ q.first + p.count then page - q.first + p.first else p.first
  let stay := PageRange.of a newSize
  let stays := !(now.inSpace p && x.movable p) && !x.files.any (x.stillMapsIn p)
  let v ← orUnmodelled (x.files.find? (x.stillMaps · last))
  let v ← orUnmodelled (x.files.find? fun v => v.shared && x.stillMaps v page)
  let whole :=
  let x ← get
  let x ← getMm
  let x ← getMm
  let x ← getMm
  let x ← getMm
  let y := endDiscard q (movePages p q x)
  mapNamed A cause (flagIf fixed to) size prot kind v.file (inBytes (v.filePage page))
  match ← allocateAt A (fun _ => .map cause (if keeps then nowhere else p) q q none)
  match ← allocateAt A (fun _ => .map cause nowhere nowhere gained none) extend with
  match ← allocateIn A cause nowhere hint (some room) (moveContents p) with
  match ← allocateIn A cause p stay room (moveFiles p) with
  match ← allocateIn A cause p stay room (movePages p) with
  notify (.growing v.number p.address (inBytes p.count) gained)
  notify (.mapsAnew v.number a (inBytes (pagesFor size.toNat)))
  pure stay.address
  setLocked p false
  spareVdso q
  spareVdso tail
  when (x.movable ⟨page, 1⟩) (failAmong EINVAL remapErrors)
  when (x.sealed.get p.first) (failAmong EPERM remapErrors)
  when (x.surelyUnmapped p.first)
  when first do releaseFileMaps (← getModifyMm leave) q
  whole x
  { setProt (q.drop p.count) readWrite (movePages p q x) with
  { updatePages q (fun page _ => moved (page - q.first)) marked with
  | .discarding old => .discarding old
  | .granted _ _ => pure a
  | .granted x _ => do
  | .granted x q => do
  | .granted x q => do
  | .granted y q => do
  | .refused _ error => do
  | .refused _ error => do
  | .refused _ error => failRefused ENOMEM remapErrors error
  | .refused _ error => failRefused ENOMEM remapErrors error
  | .refused y _ => do
  | _ => .inTransition
-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-! `mremap`. -/
/-- `MREMAP_DONTUNMAP`, with a hint. -/
/-- A discard goes on where the page was. -/
/-- All pages show files, whose mappings started in `p` and have nothing left outside it. -/
/-- As `movePages`, but zeros stay behind, unlocked and out of use for now. -/
/-- Linux may let go of the files at the target first. A failure may come half way, but `p` stays if
/-- Linux may move pages to a place that the allocator allows, and back. -/
/-- Pages that were loaded may only grow in place. A range that passes the end of the space must
/-- The pages gained are out of use, or `maybeMapped` if the first page is missing from `pages`.
/-- The pages gained are writable until the file has been read into them. -/
/-- The pages of `p` move to `q`. Pages gained are zero, with the rights and lock of the first. -/
/-- Unless it is told to, memory moves only to gain pages. It ends past `taskSize` only if it
/-- What is gained is a new mapping, which goes on from the one at the last page. -/
/-- With an old size of zero, a shared file is mapped once more. -/
@[expose] public section
def demandMovable (p : PageRange) (x : MmState) : M Unit := demand (x.movable p)
def duplicateShared (a size flags to : U64) : M U64 := do
def growFile (room : Option PageRange) (p stay : PageRange) : M U64 := do
def growInPlace (x : MmState) (a newSize : U64) (p gained : PageRange) : M U64 := do
def MmState.wholeFiles (x : MmState) (p : PageRange) : Bool :=
def moveAndKeep (p hint room : PageRange) : M U64 := do
def moveContents (p q : PageRange) (x : MmState) : MmState :=
def moveFiles (p q : PageRange) (x : MmState) : MmState :=
def moveFixed (keeps : Bool) (p q : PageRange) : M U64 := do
def movePages (p q : PageRange) (x : MmState) : MmState :=
def mremap (i : Nat) (a size newSize flags to : U64) : M U64 := do
def mremapRange (i : Nat) (a size newSize flags to : U64) : M U64 := do
def PageState.leftBehind : PageState → PageState
def remapErrors : List Errno := [EPERM, EAGAIN, ENOMEM, EACCES, EFAULT, EINVAL]
def resize (room : Option PageRange) (p stay : PageRange) : M U64 := do
def resizeAnonymous (room : Option PageRange) (p stay : PageRange) : M U64 := do
def shrinkFile (stay tail : PageRange) : M U64 := do
def tryPlace (i : Nat) (room : Option PageRange) (moved new : PageRange) : M Unit := do
end X86.User.Linux
gain pages. -/
Growing the stack into free pages above it is undefined: they would count against its limit. -/
it was to grow, as only one mapping can. -/
may do so in place. -/
module
namespace X86.User.Linux
public import X86User.Linux.Mm.Mmap
variable (A : Allocator) (cause : SyscallArgs)
