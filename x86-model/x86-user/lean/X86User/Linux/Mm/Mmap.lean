-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
module

public import X86User.Linux.External.Marshal
public import X86User.Linux.Mm.Touch

/-! `mmap`, `munmap`, `shmat`, `shmdt` and `brk`. Mapping a file reads it. -/

@[expose] public section
namespace X86.User.Linux

/-- The result is the number of bytes read. Nothing is pinned, since no thread can rely on the pages
before the call returns. -/
def readChunk (file offset a : U64) (size : Nat) : M U64 := do
  match ← askWorld (.readMapping file offset size) (·.length ≤ᵇ size) (·.dying) with
  | some bytes => do
    store a bytes
    pure (Bits.ofNat 64 bytes.length)
  | none => do
    notify (.mapped none)
    fail EINTR

/-- Ask for what is left until nothing is, or nothing comes. The result is the address after the
last byte read. -/
def readFile (file offset a : U64) (size : Nat) : (chunks : Nat) → M U64
  | .zero => pure a
  | .succ chunks => do
    let count ← readChunk file offset a size
    match count == 0#64 || count.toNat == size with
    | true => pure (a + count)
    | false => readFile file (offset + count) (a + count) (size - count.toNat) chunks

/-- Record the frames of pages that were just filled. Their rights will change. -/
def markFileBacked (p : PageRange) (x : MmState) : MmState :=
  setRightsExact p (fun _ => false)
    { x with immovable := ⟨x.frame p.first, p.count⟩ :: x.immovable }

/-- The pages still have the frames that were filled. -/
def MmState.stillFilled (x : MmState) (v : FileMap) : Bool :=
  (List.range v.pages.count).all fun k =>
    (x.pages.get (v.pages.first + k)).any (·.frame == v.frame + k)

def addFileMap (v : FileMap) (x : MmState) : MmState :=
  let cached := fun page => if v.shared then x.pageCacheFrame v.file (v.filePage page) else none
  let reuse := fun page (m : UserPage) => { m with frame := (cached page).getD m.frame }
  let adds := v.shared && v.pages.toList.any fun page => (cached page).isNone
  let known := updateTotals v.pages x
    { x with
      files := v :: x.files, nextMapping := v.number + 1
      pageCache := if adds then v :: x.pageCache else x.pageCache
      lastMapping := v.pages.set (fun _ => v.number) x.lastMapping
      shared := v.frames.set (v.shared || x.shared.get ·) x.shared }
  updatePages v.pages (fun page => Option.map (reuse page)) known

/-- Past the end of the file, the rest of its page is zeroed and later pages fault. -/
def populateFromFile (a size prot file offset : U64) (shared zeros segment : Bool) : M Unit := do
  let p := PageRange.of a size
  let bytes := p.count * pageBytes
  let frame := (← getModifyMm (markFileBacked p)).frame p.first
  let stop ← if zeros then pure (a + Bits.ofNat 64 bytes) else readFile file offset a bytes bytes
  let made : MmState → FileMap := fun x =>
    { number := x.nextMapping, file := file, pages := p, offset := pageOf offset
      frame := frame, shared := shared, segment := segment, neverWritable := !has prot PROT_WRITE }
  let past := PageRange.span (pagesFor stop.toNat) p.stop
  let opened :=
    fun x => setPageState past [.normal] .pastEnd (setProt p prot (addFileMap (made x) x))
  store stop ((List.range (past.first * pageBytes - stop.toNat)).map fun _ => 0#8)
  request (.flushCode State.cannotRun)
  let x ← getModifyState fun y =>
    if y.stillFilled (made y.mm) then invalidatePrivateMaps (onMm opened y) else y
  demand (x.stillFilled (made x.mm)
    && (!has prot PROT_EXEC || !p.toList.any (opened x.mm).mayStillRun))
  notify (.mapped (some (x.nextMapping, a)))

/-- The address, the lock or the rights are not allowed. -/
def mapDenied : List Errno := [EPERM, EACCES]

/-- New pages that may be locked may also pass the limit on locked memory. -/
def MmState.mapErrors (x : MmState) (cause : SyscallArgs) : List Errno :=
  if x.mapsLocked cause then EAGAIN :: mapDenied else mapDenied

/-- No file is named, and the pages are of ordinary size. -/
def isZeros (flags : U64) : Bool :=
  hasFlags flags MAP_ANONYMOUS (~~~(MAP_ANONYMOUS ||| MAP_HUGETLB))

/-- The error for flags with which no mapping is made. -/
def badMapFlags (flags : U64) : Option Errno :=
  let type := flags &&& MAP_TYPE
  let third := if isZeros flags then MAP_DROPPABLE else MAP_SHARED_VALIDATE
  if ![MAP_SHARED, MAP_PRIVATE, third].contains type then some EINVAL
  else if type == MAP_SHARED_VALIDATE && has flags (~~~(LEGACY_MAP_MASK ||| MAP_SYNC)) then
    some EOPNOTSUPP
  else none

def errorAmong {α : Type} (allowed : Errno → Bool) : OrError α → Bool
  | .error number => allowed number
  | .ok _ => true

def lockIfAsked (flags a size : U64) : M Unit :=
  when (has flags MAP_LOCKED) (modifyMm (setLocked (.of a size) true))

def setBrk (to : Nat) (x : MmState) : MmState :=
  { unmap (.between to x.brk) (mapFresh (.between x.brk to) readWrite x) with brk := to }

variable (A : Allocator) (cause : SyscallArgs)

/-- The pages are in doubt before they are promised: an access may have begun while they were
free. -/
def mapWithin (room : Option PageRange) (hint : PageRange) (prot : U64) (usual : MmState → Errno) :
    M U64 := do
  let give := fun p x => setPageState p [.normal] .inTransition (mapFresh p prot x)
  match ← allocateIn A cause nowhere hint room give with
  | .granted _ p => do
    modifyMm (setPageState p [.inTransition] .normal)
    pure p.address
  | .refused x error =>
    let free := room.isSome || x.allPages hint Option.isNone
    failRefused (usual x) (ENOMEM :: if free then x.mapErrors cause else mapDenied) error

/-- A refusal leaves what was there, unless it may come `late`, as for `shmat` and `mremap`. The old
pages may show until their files are let go. -/
def mapFixed (p : PageRange) (prot : U64) (late : Bool) : M U64 := do
  let old ← getModifyMm (restrictProt p PROT_NONE)
  let held := if old.files.any (old.endsIn p) then p else nowhere
  let closed := fun x => restrictProt held PROT_NONE (mapFresh p prot x)
  match ← allocateAt A (fun _ => .map cause nowhere p p none) closed with
  | .granted _ _ => do
    modifyMm (restoreProt held (mapFresh held prot old))
    pure p.address
  | .refused x error => do
    modifyMm (restoreProt p old)
    when (late && !x.sealedIn p) (unmapPrefix p)
    failRefused (x.changeError p) (ENOMEM :: x.mapErrors cause) error

/-- Faults wait for the call, so zeros replace data in one step. A refusal may come before Linux
locks the space. -/
def replaceData (p : PageRange) (prot : U64) : M U64 := do
  modifyOrFail A cause nowhere mapDenied fun x => x
  drain
  grantOrFail A (.map cause nowhere p p none) ENOMEM ((← getMm).mapErrors cause) (mapFresh p prot)
  pure p.address

/-- An address that is not fixed is only a hint, and zero is none. Under `MAP_32BIT` the place is in
the second GiB or, with a hint, below 2 GiB. Flags are tested after the place. -/
def mapAnonymous (flags a size prot : U64) : M U64 := do
  let x ← get
  let p := PageRange.of a size
  let low : PageRange := if p.first == 0 then ⟨gibPages, gibPages⟩ else .span 1 (2 * gibPages)
