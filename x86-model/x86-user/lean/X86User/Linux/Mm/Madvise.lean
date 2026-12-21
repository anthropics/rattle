




























      && (stack || x.anonymousAt page || x.showsFile page || x.asLoaded page)
      forM dropLazyFree q.toList
      m.state
      mark
      ⟨page, q.count + 1⟩ :: rest
    (setPageState p [.normal, .lazyFree, .guard, .lost] .guarding (endDiscard p x))
    (shared := false) (zeros := false) (segment := false)
    c (.span first stop)
    demand ((← getModifyMm (endDiscard q)).discardable q)
    demand (PageRange.span first stop).valid
    else .inTransition
    else if x.anonymousAt page || x.isStack page then .discarding m.frame
    else if x.asLoaded page then if x.alwaysReadOnly page then m.state else .lost
    else ⟨page, 1⟩ :: q :: rest
    failInterrupted i ERESTARTNOINTR
    forM (fun v => forM (mapAnew v) (copies v)) (files.filter (!·.tracksFile))
    forM round (List.range ((← choose (.upTo q.count)) + 1))
    if files.any (x.stillMaps · page) || ![PageState.normal, .lazyFree].contains m.state then
    if q.first == page + 1 && x.rightsAt page == x.rightsAt q.first then
    let copies := fun v => (q.toList.filter (x.stillMaps v)).foldr x.joinRun []
    let mark := advising q [.guarding] (setPageState q [.normal] .lazyFree)
    let round := fun _ => do
    mark
    match x.pages.get page with
    modifyMm (mark (← choose (.upTo (p.count - 1))))
    modifyMm (setPageState p [.guarding] .lost)
    modifyMm (startDiscard q)
    modifyMm (startDiscard q)
    notify .guardsRestart
    on (madviseDontneed (kind == MADV_DONTNEED_LOCKED))
    on (untilLocked never never (madviseCold A cause))
    scanMm (unfreeZeroPages q)
    setForkAdvice ⟨p.first, count⟩ (fun page => f (x.forkAdvice.get page)) x
    walk never (madviseFork A cause fun m => { m with dontFork := kind == MADV_DONTFORK })
    walk never (madviseFork A cause fun m => { m with wipeOnFork := false })
    x.stillMaps v page && x.rightsExact.get page && x.rightsAt page == prot)
    { m with state := if m.lingers == some m.frame && !used m.frame then .normal else m.state }
    { setForkAdvice p y.forkAdvice.get (mapFresh p readWrite y) with locked := y.locked }
    | none => x.surelyFree page
    | some m => m.state != .guarding
  advising p [.guarding] (setPageState p [.guard] .unguarding)
  advising p [.guarding] (setPageState p [.unguarding] .normal)
  advising p [.inTransition, .guarding, .unguarding] fun x => noteChange .madvise nowhere
  askAndVisit A cause ENOMEM [EFAULT, EINVAL] p
  demand (p.toList.all fun k => (x.pages.get k).isNone || x.anonymousAt k)
  demand (p.toList.all fun page =>
  demand (size == 0#64)
  demand (x.discardable p)
  demandCopiesStay p
  drain
  drain
  editPages p fun _ m =>
  else if kind == MADV_COLD || kind == MADV_PAGEOUT then
  else if kind == MADV_COLLAPSE then on (askAndVisit A cause ENOMEM [EAGAIN, EBUSY, EINVAL])
  else if kind == MADV_DONTFORK || kind == MADV_DOFORK then
  else if kind == MADV_DONTNEED || kind == MADV_DONTNEED_LOCKED then
  else if kind == MADV_FREE then on freePages
  else if kind == MADV_GUARD_INSTALL then on (untilLocked never never (madviseGuardInstall i))
  else if kind == MADV_GUARD_REMOVE then walk never madviseGuardRemove
  else if kind == MADV_KEEPONFORK then
  else if kind == MADV_REMOVE then on fun _ => madviseRemove i (.of a size)
  else if kind == MADV_WILLNEED then on (askAndVisit A cause EBADF [])
  else if kind == MADV_WIPEONFORK then walk (·.showsFile) (madviseWipeOnFork A cause)
  else if lastingAdvice.contains kind then walk never (setAdvice A cause [EINVAL] fun x => x)
  else probeAdvice kind size
  failAtHole x p p
  failIf (![MADV_MERGEABLE, MADV_HWPOISON, MADV_SOFT_OFFLINE].contains kind) EINVAL
  failIf (misaligned a) EINVAL
  failIf (stop != p.stop) EINVAL
  failIf (x.anonymousAt p.first) EINVAL
  failIf (← chance .featureMissing) EINVAL
  faultIn A p
  grantOrFail A (.modify cause p) EAGAIN (if plain then [] else others) give
  if evenLocked then untilRefused special never discard p else untilLocked special never discard p
  if kind == MADV_POPULATE_READ || kind == MADV_POPULATE_WRITE then on (populate A cause)
  let discard := fun (q : PageRange) => do
  let files := x.files.filter (x.stillMapsIn p)
  let files := x.files.filter fun v => v.tracksFile && x.stillMapsIn p v
  let first := p.find (!x.surelyFree ·)
  let free := fun (q : PageRange) => do
  let kind := advice.field 0 32
  let mark := fun count x =>
  let on := onPages a size
  let passed ← choose (.upTo (if p.toList.any (may x) then p.count else 0))
  let plain := (← getMm).anonymousOrFree p
  let prot := x.rightsAt p.first
  let special := fun _ page => unsure.any (x.stillMaps · page)
  let stack := x.unsealedStack p
  let state := fun page (m : UserPage) =>
  let stop := min ((p.drop passed).find (may x)) (p.find (must x))
  let unsure := if ← chance .fails then files.filter (·.tracksFile) else []
  let v ← orUnmodelled (x.files.find? (x.stillMaps · p.first))
  let walk := fun must c => on (untilRefused never must c)
  let words := [v.number, v.filePage p.first * pageBytes, p.count * pageBytes].map (Bits.ofNat 64)
  let x ← getMm
  let x ← getMm
  let x ← getMm
  let x ← getMm
  let x ← getModifyMm fun y =>
  madviseFork A cause (fun m => { m with wipeOnFork := true }) p
  modifyMm fun x => setPageState p [.guarding] .guard (zeroPages p x)
  modifyMm fun x => { x with hasFreed := true }
  notify (.mapsAnew v.number p.address (inBytes p.count))
  onFail (setAdvice A cause [EPERM, EINVAL] (mark p.count) p) fun _ => do
  p.toList.all fun page =>
  populateFromFile p.address (inBytes p.count) prot v.file (inBytes (v.filePage p.first))
  releaseFileMaps x p
  spareVdso p
  spareVdso p
  untilLocked never (·.showsFile) free p
  untilRefused fun x page => may x page || x.mayBeLocked page
  void (askWhile i .madvise .zero (fun y => p.toList.all (y.stillMaps v)) (words.map .value))
  when (!(← getMm).anonymousOrFree p) (askAllocator A cause p EINVAL [])
  when (!v.shared) (failAmong EACCES [EINVAL])
  when (first <ᵇ stop) do
  when (optionalAdvice.contains kind) (askAllocator A cause nowhere EINVAL [])
  when (← boundedChance i .madvise .fails) do
  x.mustFault .write (inBytes page) && !x.allocHistory.any (·.1.protects page)
  zeroPages p (editPages p (fun page m => { m with state := state page m }) x)
  | .modify cause p => cause.call == .mprotect && p.contains page
  | [] => [⟨page, 1⟩]
  | _ => false
  | q :: rest =>
-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-! `madvise`. -/
/-- A failure has changed the pages before some page. -/
/-- A freed page of zeros is back in use, since dropping it changes nothing. -/
/-- Advice goes up through the pages. It stops with EINVAL at one that `may` refuse it, or at the
/-- Advice that Linux may be built without. -/
/-- Advice to page out. Pages that are not anonymous may refuse it. -/
/-- Copies of a file are read again, and pages that follow one may refuse. Linux goes page by page,
/-- Files cannot be freed. Linux goes page by page, so a page used during the call may still be
/-- It may start again half way if pages come back, but not for ever. -/
/-- Lasting advice may lack room to split a mapping. `others` are not for anonymous pages. -/
/-- Locked pages refuse it too. -/
/-- Other advice is unknown to Linux, or is modelled only when it names no bytes. -/
/-- Pages go out of use, but for those that follow a file. Anonymous ones get zeros, and loaded ones
/-- The page cannot be written, and no `mprotect` has named it. -/
/-- The page joins the first range if it lies just below it and has the same rights. -/
/-- The pages are stack, or each is anonymous or has a file. Holes are sure, and none is getting a
/-- The pages become a new mapping of the file of `v`. -/
/-- The world makes a hole in the file. The request names the mapping, the offset in the file and
@[expose] public section
abbrev PageTest := MmState → Nat → Bool
def AllocRequest.protects (page : Nat) : AllocRequest → Bool
def freePages (p : PageRange) : M Unit := do
def madvise (i : Nat) (a size advice : U64) : M Unit := do
def madviseCold (p : PageRange) : M Unit := do
def madviseDontneed (evenLocked : Bool) (p : PageRange) : M Unit := do
def madviseFork (f : ForkAdvice → ForkAdvice) (p : PageRange) : M Unit := do
def madviseGuardInstall (i : Nat) (p : PageRange) : M Unit := do
def madviseGuardRemove (p : PageRange) : M Unit := do
def madviseRemove (i : Nat) (p : PageRange) : M Unit := do
def madviseWipeOnFork (p : PageRange) : M Unit := do
def mapAnew (v : FileMap) (p : PageRange) : M Unit := do
def MmState.alwaysReadOnly (x : MmState) (page : Nat) : Bool :=
def MmState.discardable (x : MmState) (p : PageRange) : Bool :=
def MmState.joinRun (x : MmState) (page : Nat) : List PageRange → List PageRange
def never : PageTest := fun _ _ => false
def optionalAdvice : List Nat := [MADV_UNMERGEABLE, MADV_HUGEPAGE, MADV_NOHUGEPAGE, MADV_COLLAPSE]
def populate (p : PageRange) : M Unit := do
def probeAdvice (kind : Nat) (size : U64) : M Unit := do
def setAdvice (others : List Errno) (give : MmState → MmState) (p : PageRange) : M Unit := do
def startDiscard (p : PageRange) (x : MmState) : MmState :=
def unfreeZeroPages (p : PageRange) (used : Nat → Bool) : MmState → MmState :=
def untilLocked (may : PageTest) : PageTest → (PageRange → M Unit) → PageRange → M Unit :=
def untilRefused (may must : PageTest) (c : PageRange → M Unit) (p : PageRange) : M Unit := do
end X86.User.Linux
first that `must`. It skips holes, then fails with ENOMEM. `c` gets the pages reached. -/
freed: marking and dropping repeat, and a last marking follows. Pages in swap go at once. -/
guard. -/
module
namespace X86.User.Linux
public import X86User.Linux.Mm.Mmap
so it may discard what another call has put back into use meanwhile. -/
that may have been written are lost. -/
the size. The mapping must stay until the reply. -/
variable (A : Allocator) (cause : SyscallArgs)
