-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
module

public import X86User.Linux.Mm.Mmap

/-! `madvise`. -/

@[expose] public section
namespace X86.User.Linux

abbrev PageTest := MmState → Nat → Bool

def never : PageTest := fun _ _ => false

/-- Advice goes up through the pages. It stops with EINVAL at one that `may` refuse it, or at the
first that `must`. It skips holes, then fails with ENOMEM. `c` gets the pages reached. -/
def untilRefused (may must : PageTest) (c : PageRange → M Unit) (p : PageRange) : M Unit := do
  let x ← getMm
  let first := p.find (!x.surelyFree ·)
  let passed ← choose (.upTo (if p.toList.any (may x) then p.count else 0))
  let stop := min ((p.drop passed).find (may x)) (p.find (must x))
  when (first <ᵇ stop) do
    demand (PageRange.span first stop).valid
    c (.span first stop)
  failIf (stop != p.stop) EINVAL
  failAtHole x p p

/-- Locked pages refuse it too. -/
def untilLocked (may : PageTest) : PageTest → (PageRange → M Unit) → PageRange → M Unit :=
  untilRefused fun x page => may x page || x.mayBeLocked page

/-- The pages are stack, or each is anonymous or has a file. Holes are sure, and none is getting a
guard. -/
def MmState.discardable (x : MmState) (p : PageRange) : Bool :=
  let stack := x.unsealedStack p
  p.toList.all fun page =>
    match x.pages.get page with
    | none => x.surelyFree page
    | some m => m.state != .guarding
      && (stack || x.anonymousAt page || x.showsFile page || x.asLoaded page)

/-- The page joins the first range if it lies just below it and has the same rights. -/
def MmState.joinRun (x : MmState) (page : Nat) : List PageRange → List PageRange
  | [] => [⟨page, 1⟩]
  | q :: rest =>
    if q.first == page + 1 && x.rightsAt page == x.rightsAt q.first then
      ⟨page, q.count + 1⟩ :: rest
    else ⟨page, 1⟩ :: q :: rest

/-- The pages become a new mapping of the file of `v`. -/
def mapAnew (v : FileMap) (p : PageRange) : M Unit := do
  notify (.mapsAnew v.number p.address (inBytes p.count))
  let x ← getModifyMm fun y =>
    { setForkAdvice p y.forkAdvice.get (mapFresh p readWrite y) with locked := y.locked }
  let prot := x.rightsAt p.first
  demand (p.toList.all fun page =>
    x.stillMaps v page && x.rightsExact.get page && x.rightsAt page == prot)
  populateFromFile p.address (inBytes p.count) prot v.file (inBytes (v.filePage p.first))
    (shared := false) (zeros := false) (segment := false)
  releaseFileMaps x p

def AllocRequest.protects (page : Nat) : AllocRequest → Bool
  | .modify cause p => cause.call == .mprotect && p.contains page
  | _ => false

/-- The page cannot be written, and no `mprotect` has named it. -/
def MmState.alwaysReadOnly (x : MmState) (page : Nat) : Bool :=
  x.mustFault .write (inBytes page) && !x.allocHistory.any (·.1.protects page)

/-- Pages go out of use, but for those that follow a file. Anonymous ones get zeros, and loaded ones
that may have been written are lost. -/
def startDiscard (p : PageRange) (x : MmState) : MmState :=
  let files := x.files.filter fun v => v.tracksFile && x.stillMapsIn p v
  let state := fun page (m : UserPage) =>
    if files.any (x.stillMaps · page) || ![PageState.normal, .lazyFree].contains m.state then
      m.state
    else if x.asLoaded page then if x.alwaysReadOnly page then m.state else .lost
    else if x.anonymousAt page || x.isStack page then .discarding m.frame
    else .inTransition
  zeroPages p (editPages p (fun page m => { m with state := state page m }) x)

/-- Copies of a file are read again, and pages that follow one may refuse. Linux goes page by page,
so it may discard what another call has put back into use meanwhile. -/
def madviseDontneed (evenLocked : Bool) (p : PageRange) : M Unit := do
  spareVdso p
  let x ← getMm
  let files := x.files.filter (x.stillMapsIn p)
  demand (x.discardable p)
  drain
  let unsure := if ← chance .fails then files.filter (·.tracksFile) else []
  let discard := fun (q : PageRange) => do
    let copies := fun v => (q.toList.filter (x.stillMaps v)).foldr x.joinRun []
    modifyMm (startDiscard q)
    forM (fun v => forM (mapAnew v) (copies v)) (files.filter (!·.tracksFile))
    modifyMm (startDiscard q)
    demand ((← getModifyMm (endDiscard q)).discardable q)
  let special := fun _ page => unsure.any (x.stillMaps · page)
  if evenLocked then untilRefused special never discard p else untilLocked special never discard p

/-- The world makes a hole in the file. The request names the mapping, the offset in the file and
the size. The mapping must stay until the reply. -/
def madviseRemove (i : Nat) (p : PageRange) : M Unit := do
  let x ← getMm
