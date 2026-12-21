-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
module

public import X86User.Linux.Mm.Mmap

/-! `mremap`. -/

@[expose] public section
namespace X86.User.Linux

/-- The pages of `p` move to `q`. Pages gained are zero, with the rights and lock of the first. -/
def movePages (p q : PageRange) (x : MmState) : MmState :=
  let moved := fun i =>
    if i <ᵇ p.count then x.pages.get (p.first + i)
    else (x.pages.get p.first).map fun m => { m with frame := x.nextFrame + i, state := .normal }
  let source := fun page => if page <ᵇ q.first + p.count then page - q.first + p.first else p.first
  let left := setRightsExact q (fun page => x.rightsExact.get (source page)) (unmap p x)
  let marked := setForkAdvice q (fun page => x.forkAdvice.get (source page)) left
  { updatePages q (fun page _ => moved (page - q.first)) marked with
    nextFrame := x.nextFrame + q.count
    locked := x.locksWith q fun page => x.locked.get (source page) }

/-- A discard goes on where the page was. -/
def PageState.leftBehind : PageState → PageState
  | .discarding old => .discarding old
  | _ => .inTransition

/-- As `movePages`, but zeros stay behind, unlocked and out of use for now. -/
def moveContents (p q : PageRange) (x : MmState) : MmState :=
  let y := endDiscard q (movePages p q x)
  let left := fun page => (x.pages.get page).map fun m =>
    { m with frame := y.nextFrame + page - p.first, state := m.state.leftBehind }
  setLocked p false
    { updatePages p (fun page _ => left page) y with nextFrame := y.nextFrame + p.count }

/-- All pages show files, whose mappings started in `p` and have nothing left outside it. -/
def MmState.wholeFiles (x : MmState) (p : PageRange) : Bool :=
  let found := x.files.filter (x.stillMapsIn p)
  found.all (fun v => p.contains v.pages.first && x.endsIn p v)
    && p.toList.all fun page => found.any (x.stillMaps · page)

/-- The pages gained are writable until the file has been read into them. -/
def moveFiles (p q : PageRange) (x : MmState) : MmState :=
  let moved := fun (v : FileMap) =>
    { v with pages := ⟨v.pages.first - p.first + q.first, v.pages.count⟩ }
  { setProt (q.drop p.count) readWrite (movePages p q x) with
    files := x.files.map fun v => if x.stillMapsIn p v then moved v else v
    lastMapping := q.set (fun page => x.lastMapping.get (page - q.first + p.first)) x.lastMapping }

def remapErrors : List Errno := [EPERM, EAGAIN, ENOMEM, EACCES, EFAULT, EINVAL]

variable (A : Allocator) (cause : SyscallArgs)

def demandMovable (p : PageRange) (x : MmState) : M Unit := demand (x.movable p)

def resizeAnonymous (room : Option PageRange) (p stay : PageRange) : M U64 := do
  demandMovable p (← getMm)
  match ← allocateIn A cause p stay room (movePages p) with
  | .granted x q => do
    demandMovable p x
    pure q.address
  | .refused _ error => failRefused ENOMEM remapErrors error

/-- Linux may let go of the files at the target first. A failure may come half way, but `p` stays if
it was to grow, as only one mapping can. -/
def moveFixed (keeps : Bool) (p q : PageRange) : M U64 := do
  failIf (!p.disjoint q || (keeps && p.count != q.count)) EINVAL
  spareVdso q
  let old ← getModifyMm (restrictProt q PROT_NONE)
  demandMovable p old
  let first := (← chance .targetFirst) && !old.sealedIn q
  let leave := fun (y : MmState) =>
    { y with lastMapping := q.set (fun _ => y.nextMapping) y.lastMapping }
  when first do releaseFileMaps (← getModifyMm leave) q
  match ← allocateAt A (fun _ => .map cause (if keeps then nowhere else p) q q none)
    fun y => if keeps then moveContents p q y else movePages p q y with
  | .granted x _ => do
    demandMovable p x
    when keeps (modifyMm (setPageState p [.inTransition] .normal))
    pure q.address
  | .refused _ error => do
    let gone := if first then q else nowhere
    let x ← getModifyMm fun y => liftStack gone.contains (unmap gone
      (if p.count <ᵇ q.count then restoreProt q old y
        else { unmap p y with maybeMapped := p :: q :: y.maybeMapped }))
    when first (releaseFileMaps x q)
    when (!first) (unmapPrefix q)
    failRefused ENOMEM remapErrors error

/-- `MREMAP_DONTUNMAP`, with a hint. -/
def moveAndKeep (p hint room : PageRange) : M U64 := do
  failIf (p.count != hint.count || !p.disjoint hint) EINVAL
  demandMovable p (← getMm)
  match ← allocateIn A cause nowhere hint (some room) (moveContents p) with
  | .granted x q => do
    demandMovable p x
    modifyMm (setPageState p [.inTransition] .normal)
    pure q.address
  | .refused _ error => failRefused ENOMEM remapErrors error

def shrinkFile (stay tail : PageRange) : M U64 := do
  spareVdso tail
  grantOrFail A (.unmap cause tail) ENOMEM remapErrors (unmap tail)
  pure stay.address

