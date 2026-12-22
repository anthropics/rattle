
































        spareVdso p
        void (allocateAt A (fun _ => .unmap cause p) (unmap p))
      (faultIn A (.of start size))
      (if unseen then [ENOMEM, EPERM] else [ENOMEM]) (unmap p)))
      (if zeros then failAmong ENFILE [ENOSPC] else failAny)
      demand (a != 0#64 || size == 0#64)
      demandCopiesStay gained
      failAny)
      files := v :: x.files, nextMapping := v.number + 1
      frame := frame, shared := shared, segment := segment, neverWritable := !has prot PROT_WRITE }
      lastMapping := v.pages.set (fun _ => v.number) x.lastMapping
      pageCache := if adds then v :: x.pageCache else x.pageCache
      pure to
      shared := v.frames.set (v.shared || x.shared.get ·) x.shared }
      when (x.isPageRange a size) do
      || !has flags (MAP_GROWSDOWN ||| flagIf (type == MAP_DROPPABLE) MAP_LOCKED)))
      || (size.field 0 21 == 0 && flags.field 26 6 != 30))
    && (!has prot PROT_EXEC || !p.toList.any (opened x.mm).mayStillRun))
    && (has flags MAP_HUGETLB
    && x.files.all fun w => w.file != v.file || w.segment
    (askWorld (.openSegment id flags) validError (·.dying))
    (failAmong ENOMEM mapDenied)
    (flagIf (!zeros) offset)
    (mapNamed A cause start found.2 prot (MAP_SHARED ||| fixed) found.1 0#64 (segment := true)
    (x.pages.get (v.pages.first + k)).any (·.frame == v.frame + k)
    AllocRequest.map cause nowhere (.between to.toNat y.brk) (.between y.brk to.toNat) none
    demand (!has flags MAP_HUGETLB || !has flags MAP_FIXED
    demand (!has flags MAP_HUGETLB)
    demand (x.isPageRange a size)
    demand (x.isPageRange a size)
    else ([ENOMEM, ENFILE, ENOSPC, EINVAL, EEXIST, EAGAIN] ++ mapDenied).contains error
    else mapFixed A cause p prot (cause.call != .mmap)
    fail EINTR
    failRefused (usual x) (ENOMEM :: if free then x.mapErrors cause else mapDenied) error
    failRefused (x.changeError p) (ENOMEM :: x.mapErrors cause) error
    fun x => setPageState past [.normal] .pastEnd (setProt p prot (addFileMap (made x) x))
    if isPrivateZeros flags && (← getMm).staysData p prot then replaceData A cause p prot
    if y.stillFilled (made y.mm) then invalidatePrivateMaps (onMm opened y) else y
    let count ← readChunk file offset a size
    let file ← orFail reply.1
    let free := room.isSome || x.allPages hint Option.isNone
    let p := PageRange.of a size
    let start ← mapAnonymous A cause flags a size prot
    let unseen := p.toList.any fun page => (x.pages.get page).isNone && !x.surelyUnmapped page
    let x ← getMm
    let x ← getModifyState (onMm (splitStack p))
    lockIfAsked flags start size
    M U64 := do
    mapFile A cause a size prot flags fd offset
    mapNamed A cause a size prot flags file (flagIf (!zeros) offset) (segment := false)
    mapWithin A cause none p prot taken
    match count == 0#64 || count.toNat == size with
    match ← allocateAt A want (setBrk to.toNat) with
    mayFail other
    modifyMm (restoreProt held (mapFresh held prot old))
    modifyMm (restoreProt p old)
    modifyMm (setPageState p [.inTransition] .normal)
    notify (.mapped none)
    notify (.mapped none)
    pure (Bits.ofNat 64 bytes.length)
    pure (Bits.ofNat 64 x.brk)
    pure p.address
    pure p.address
    pure start
    segment
    some EOPNOTSUPP
    spareVdso p
    spareVdso p
    store a bytes
    when (!p.toList.all x.surelyUnmapped) (grantOrFail A (.unmap cause p) (x.changeError p)
    when (badMapFlags flags).isNone (mayUnmapOld A cause flags a size reply.2)
    when (has flags MAP_LOCKED || (has flags MAP_POPULATE && !has flags MAP_NONBLOCK))
    when (late && !x.sealedIn p) (unmapPrefix p)
    when late do when (← chance .failsLate) do
    { number := x.nextMapping, file := file, pages := p, offset := pageOf offset
    { x with
    { x with immovable := ⟨x.frame p.first, p.count⟩ :: x.immovable }
    | .granted _ gained => do
    | .refused y _ => pure (Bits.ofNat 64 y.brk)
    | false => readFile file (offset + count) (a + count) (size - count.toNat) chunks
    | true => pure (a + count)
    ||| flagIf (has flags SHM_EXEC) PROT_EXEC
  (List.range v.pages.count).all fun k =>
  demand (isProtection prot && !(has flags (MAP_FIXED ||| MAP_FIXED_NOREPLACE) && isErrno a)
  demand (x.stillFilled (made x.mm)
  drain
  else
  else
  else if has flags MAP_FIXED then
  else if type == MAP_DROPPABLE then mapDroppable A cause flags a size prot
  else if type == MAP_SHARED_VALIDATE && has flags (~~~(LEGACY_MAP_MASK ||| MAP_SYNC)) then
  else mapWithin A cause (some room) p prot fun _ => ENOMEM
  else none
  failIf ((a != start && !has flags SHM_RND) || (start == 0#64 && has flags SHM_REMAP)) EINVAL
  failIf (misaligned offset) EINVAL
  failIf (size == 0#64 || (← get).spacePages ≤ᵇ (PageRange.of a size).stop) EINVAL
  failIf (x.files.all fun v => v.pages.address - a != inBytes v.offset) EINVAL
  failOrSend (.openSegment id flags) isFailure
  forM (failAmong · (noPlace ++ x.mapErrors cause)) (badMapFlags flags).toList
  grantOrFail A (.map cause nowhere p p none) ENOMEM ((← getMm).mapErrors cause) (mapFresh p prot)
  hasFlags flags MAP_ANONYMOUS (~~~(MAP_ANONYMOUS ||| MAP_HUGETLB))
  if ![MAP_SHARED, MAP_PRIVATE, third].contains type then some EINVAL
  if !isZeros flags || type == MAP_SHARED then
  if has flags MAP_FIXED_NOREPLACE then
  if to.toNat <ᵇ x.startBrk || to.toNat == x.brk || (pagesFor x.brk <ᵇ above && taken) then
  if x.mapsLocked cause then EAGAIN :: mapDenied else mapDenied
  inDoubt i fun _ => v.pages
  let above := pagesFor to.toNat
  let adds := v.shared && v.pages.toList.any fun page => (cached page).isNone
  let allowed := fun error => if !zeros then validErrno error
  let bytes := p.count * pageBytes
  let cached := fun page => if v.shared then x.pageCacheFrame v.file (v.filePage page) else none
  let closed := fun x => restrictProt held PROT_NONE (mapFresh p prot x)
  let fixed := has flags (MAP_FIXED ||| MAP_FIXED_NOREPLACE)
  let fixed := if has flags SHM_REMAP then MAP_FIXED else flagIf (a != 0#64) MAP_FIXED_NOREPLACE
  let found ← orFail (reply.getD (.error EINTR))
  let frame := (← getModifyMm (markFileBacked p)).frame p.first
  let give := fun p x => setPageState p [.normal] .inTransition (mapFresh p prot x)
  let held := if old.files.any (old.endsIn p) then p else nowhere
  let known := updateTotals v.pages x
  let low : PageRange := if p.first == 0 then ⟨gibPages, gibPages⟩ else .span 1 (2 * gibPages)
  let made : MmState → FileMap := fun x =>
  let noPlace := if has flags MAP_FIXED_NOREPLACE then [ENOMEM, EEXIST] else [ENOMEM]
  let old ← getModifyMm (restrictProt p PROT_NONE)
  let opened :=
  let p := PageRange.of a size
  let p := PageRange.of a size
  let p := PageRange.of start size
  let past := PageRange.span (pagesFor stop.toNat) p.stop
  let place := do
  let prot := PROT_READ ||| flagIf (!has flags SHM_RDONLY) PROT_WRITE
  let q := Request.openMapping size prot flags (flagIf (!zeros) (Param.int.truncate fd))
  let reply := (← askWorld q (errorAmong allowed ·.1) (·.dying)).getD (.error EINTR, true)
  let reply ← askSegment id flags
  let reuse := fun page (m : UserPage) => { m with frame := (cached page).getD m.frame }
  let room := if has flags MAP_32BIT then low else x.roomFor p
  let skipped := flagIf (a == 0#64) (Bits.ofNat 64 pageBytes)
  let start := inBytes (pageOf a)
  let start ← mapAnonymous A cause flags a size prot
  let start ← onFail (mapAnonymous A cause flags a size readWrite) fun _ => do
  let stop ← if zeros then pure (a + Bits.ofNat 64 bytes) else readFile file offset a bytes bytes
  let taken := (x.pages.get above).isSome
  let taken := fun (y : MmState) => if p.toList.all y.surelyUnmapped then ENOMEM else EEXIST
  let third := if isZeros flags then MAP_DROPPABLE else MAP_SHARED_VALIDATE
  let type := flags &&& MAP_TYPE
  let type := flags &&& MAP_TYPE
  let v ← orUnmodelled (x.files.find? fun v => v.pages.address == a && x.wholeSegment v)
  let want := fun (y : MmState) =>
  let x ← get
  let x ← getMm
  let x ← getMm
  let x ← getModifyState fun y =>
  let zeros := isZeros flags
  lockIfAsked flags start size
  match ← allocateAt A (fun _ => .map cause nowhere p p none) closed with
  match ← allocateAt A (fun _ => .unmap cause v.pages) (unmap v.pages) with
  match ← allocateIn A cause nowhere hint room give with
  match ← askWorld (.readMapping file offset size) (·.length ≤ᵇ size) (·.dying) with
  modifyMm fun x => markImmovable p (setPageState p [.normal] .droppable x)
  modifyOrFail A cause nowhere mapDenied fun x => x
  notify (.mapped (some (x.nextMapping, a)))
  onFail place fun _ =>
  populateFromFile start size prot file offset (has flags MAP_SHARED) (has flags MAP_ANONYMOUS)
  populating found.2
  pure p.address
  pure start
  pure start
  request (.flushCode State.cannotRun)
  setRightsExact p (fun _ => false)
  store stop ((List.range (past.first * pageBytes - stop.toNat)).map fun _ => 0#8)
  updatePages v.pages (fun page => Option.map (reuse page)) known
  v.segment && v.pages.toList.all (x.stillMaps v)
  when (fixed && misaligned a) (failAmong EINVAL (ENOMEM :: mapDenied))
  when (has flags MAP_FIXED && !has flags MAP_FIXED_NOREPLACE) do
  when (has flags MAP_LOCKED) (modifyMm (setLocked (.of a size) true))
  when (has flags SHM_REMAP) (inDoubt i fun _ => .of start found.2)
  when (if fixed then x.spacePages ≤ᵇ p.stop else !x.isHigh p && tooLarge size)
  when (size == 0#64) (failAmong EINVAL mapDenied)
  when (skipped.ult size) (onPages (a + skipped) (size - skipped) fun p => do
  { unmap (.between to x.brk) (mapFresh (.between x.brk to) readWrite x) with brk := to }
  | .error number => allowed number
  | .granted _ _ => do
  | .granted _ p => do
  | .granted y _ => demand (y.wholeSegment v)
  | .ok _ => true
  | .refused _ _ => unmapPrefix v.pages
  | .refused x error =>
  | .refused x error => do
  | .succ chunks => do
  | .zero => pure a
  | none => do
  | some bytes => do
-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-! `mmap`, `munmap`, `shmat`, `shmdt` and `brk`. Mapping a file reads it. -/
/-- A fixed mapping may fail once the old pages are split off or, if `late`, gone. -/
/-- A refusal leaves what was there, unless it may come `late`, as for `shmat` and `mremap`. The old
/-- All of the segment is still mapped, and `mremap` has added no mapping of its file. -/
/-- An address that is not fixed is only a hint, and zero is none. Under `MAP_32BIT` the place is in
/-- Ask for what is left until nothing is, or nothing comes. The result is the address after the
/-- Faults wait for the call, so zeros replace data in one step. A refusal may come before Linux
/-- If placing fails, the call may fail as `other` does instead. -/
/-- Moving, discarding or guarding the pages is undefined. -/
/-- New pages that may be locked may also pass the limit on locked memory. -/
/-- No file is named, and the pages are of ordinary size. -/
/-- Other flags are ignored. -/
/-- Page zero is not mapped, so it is skipped. With nothing to remove it is not refused. A page that
/-- Past the end of the file, the rest of its page is zeroed and later pages fault. -/
/-- Record the frames of pages that were just filled. Their rights will change. -/
/-- The address, the lock or the rights are not allowed. -/
/-- The error for flags with which no mapping is made. -/
/-- The pages are in doubt before they are promised: an access may have begun while they were
/-- The pages still have the frames that were filled. -/
/-- The result is the new end of the heap, or the old one. A heap grows only if a page stays free
/-- The result is the number of bytes read. Nothing is pinned, since no thread can rely on the pages
/-- The segment must be whole. Linux goes piece by piece up to the size that it has now, and
/-- The world names the file. It must refuse huge pages, and need not reply in a dying process.
/-- Zeros, a private copy of a file, or a shared file. Shared zeros are a new file. With
@[expose] public section
`MAP_ANONYMOUS` ignores the descriptor and offset. -/
`MAP_HUGETLB` Linux rounds the size up, so a fixed range must be a multiple of 2 MiB and not ask for
`pages` does not show may be sealed. -/
above it. -/
before the call returns. -/
def addFileMap (v : FileMap) (x : MmState) : MmState :=
def askSegment (id flags : U64) : M (Option (OrError (U64 × U64))) :=
def badMapFlags (flags : U64) : Option Errno :=
def brk (to : U64) : M U64 := do
def errorAmong {α : Type} (allowed : Errno → Bool) : OrError α → Bool
def isZeros (flags : U64) : Bool :=
def lockIfAsked (flags a size : U64) : M Unit :=
def mapAnonymous (flags a size prot : U64) : M U64 := do
def mapDenied : List Errno := [EPERM, EACCES]
def mapDroppable (flags a size prot : U64) : M U64 := do
def mapFile (a size prot flags fd offset : U64) : M U64 := do
def mapFixed (p : PageRange) (prot : U64) (late : Bool) : M U64 := do
def mapNamed (a size prot flags file offset : U64) (segment : Bool) (other : M Unit) : M U64 := do
def mapWithin (room : Option PageRange) (hint : PageRange) (prot : U64) (usual : MmState → Errno) :
def markFileBacked (p : PageRange) (x : MmState) : MmState :=
def mayUnmapOld (flags a size : U64) (late : Bool) : M Unit :=
def mmap (a size prot flags fd offset : U64) : M U64 := do
def MmState.mapErrors (x : MmState) (cause : SyscallArgs) : List Errno :=
def MmState.stillFilled (x : MmState) (v : FileMap) : Bool :=
def MmState.wholeSegment (x : MmState) (v : FileMap) : Bool :=
def munmap (a size : U64) : M Unit := do
def populateFromFile (a size prot file offset : U64) (shared zeros segment : Bool) : M Unit := do
def readChunk (file offset a : U64) (size : Nat) : M U64 := do
def readFile (file offset a : U64) (size : Nat) : (chunks : Nat) → M U64
def replaceData (p : PageRange) (prot : U64) : M U64 := do
def setBrk (to : Nat) (x : MmState) : MmState :=
def shmat (i : Nat) (id a flags : U64) : M U64 := do
def shmdt (i : Nat) (a : U64) : M Unit := do
end X86.User.Linux
free. -/
last byte read. -/
locks the space. -/
module
namespace X86.User.Linux
pages may show until their files are let go. -/
pages of 2^30 bytes (bits 26 to 31). -/
public import X86User.Linux.External.Marshal
public import X86User.Linux.Mm.Touch
stops at a failure without reporting it. -/
the second GiB or, with a hint, below 2 GiB. Flags are tested after the place. -/
variable (A : Allocator) (cause : SyscallArgs)
