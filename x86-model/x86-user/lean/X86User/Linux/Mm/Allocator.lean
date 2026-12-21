


















































        x.movable removed && (new.count == 0 || free (new.count + 1 + x.boot.guard))
      && !x.mapsLocked cause && x.hasPlace cause removed new room
      && ((since.drop 1).find? (meets page)).any (gave (page + 1) reserves)))
      && (x.movable p || (cause.arg 2 == PROT_READ && x.allPages p Option.isSome)))
      && if cause.call == .brk then
      (x.pages.get page).any fun m => !x.touched.get m.frame && !x.shared.get m.frame)
      allocHistory := (want x, s.pages) :: x.allocHistory }
      else free (new.count - removed.count)
      || (cause.call == .madvise && !lastingAdvice.contains ((cause.arg 2).field 0 32))
      || (cause.call == .mprotect && has (cause.arg 2) PROT_GROWSDOWN)
    (0, used.countP fun page =>
    (cause.call == .brk || cause.call == .mmap)
    (endsAfter y (endsOf loaded past)).filter fun page => !gave (page + 1) (joins page past) y
    (give : MmState → MmState) : M Unit :=
    (give : MmState → MmState) : M Unit := do
    (give : PageRange → MmState → MmState) : M AllocResult :=
    (give : PageRange → MmState → MmState) : M AllocResult := do
    (new.count - moved.countP x.mappedSinceExec - removed.countP x.mappedSinceExec, 0)
    (w.cost x.mm).1 ≤ᵇ mapped - x.mapped && (w.cost x.mm).2 ≤ᵇ resident - x.resident
    [cause.source, removed, pages.getD nowhere].any (·.contains page)
    addEnds new (brought.filter new.contains ++ split.filter (!new.contains ·))
    AllocVerdict :=
    Bool :=
    cause.call == .mmap || (cause.call == .mprotect
    demandPaged := true }
    if cause.call == .brk || (charged && !flag MAP_NORESERVE) then new.count else 0
    if spares then nowhere else p
    let brought := (split.filter old.contains).map (· - old.first + new.first)
    let charged := if flag MAP_SHARED then flag MAP_ANONYMOUS else has (cause.arg 2) PROT_WRITE
    let flag := has (cause.arg 3)
    let free := fun count => (List.range' new.first count).all x.surelyUnmapped
    let given := s.pages.map fun p => liftStack (want x).removed.contains (give p x)
    let new := pages.getD nowhere
    let old := if cause.source.count <ᵇ new.count then nowhere else cause.source
    let spares := cause.call == .mincore
    let split := addEnds cause.source (addEnds removed ends)
    M Unit :=
    M Unit := do
    notify ((want x.mm).refusal x.mm error)
    Option PageRange → Bool
    pages.any (·.contains page) && test cause
    pure (.granted x.mm p)
    pure (.refused x.mm (some error))
    releaseFileMaps x.mm (want x.mm).removed
    usual x w := if within x w then place x w else .refuse ENOMEM
    x.boot.lowestPage ≤ᵇ new.first
    x.inWholeStack ⟨gained.stop, 1⟩ && (gained.count == 0 || x.mustGrowTo gained.first)
    { splitStack (want x).splits (given.getD x) with
    || ((past.find? (meets (page + 1))).any (gave page reserves)
    || (c.arg 2 == d.arg 2 && (c.call == .mprotect || (c.mapsZeros && c.arg 3 == d.arg 3))))
    || mapped <ᵇ (w.cost x.mm).1 + x.mapped || committed <ᵇ w.commits || mappings <ᵇ x.mappingEnds)
    || x.roomBelowBase new.count || x.roomBetween x.stack.legacyBase userPages new.count)
   MADV_HUGEPAGE, MADV_NOHUGEPAGE, MADV_DONTDUMP, MADV_DODUMP, MADV_WIPEONFORK, MADV_KEEPONFORK]
  (endsOf (x.bss.foldr addEnds []) x.allocHistory).countP (!x.surelyUnmapped ·)
  .allocRefused w.purpose (x.mapped + (w.cost x).1) (x.resident + (w.cost x).2) error
  /-- The answers that stand if chosen. -/
  /-- What it gives in place of any other. -/
  /-- With no error if it was allowed but does not fit or is `barred`. -/
  /-- Without this, `faultIn` is not asked, and `growStack` only for a probe. -/
  [MADV_NORMAL, MADV_RANDOM, MADV_SEQUENTIAL, MADV_DONTFORK, MADV_DOFORK, MADV_UNMERGEABLE,
  [p.first - 1, p.stop - 1].foldl (fun l page => page :: l.erase page) ends
  allocate A new (room.map (·.stop)) (fun _ => .map cause moved nowhere new room) give
  allocate A nowhere none want fun _ => give
  allows : State → AllocRequest → AllocVerdict → Bool
  allows := linuxAllows
  allows x w v := linuxAllows x w v && (grantsOutside nowhere v || !w.needsOnlyRoom x.mm
  askAllocator A cause p usual others
  c.call == .mmap && isPrivateZeros (c.arg 3) && !has (c.arg 3) MAP_DROPPABLE
  c.call == d.call && (c.call == .brk
  demandPaged : Bool
  demandPaged := false
  demandPaged := false
  fail ((error.filter others.contains).getD usual)
  failAtHole x.mm p (x.steady p)
  grantOrFail A (.modify cause p) ENOMEM others give
  grantOrFail A (.modify cause p) usual others fun x => x
  grantOrFail A (.thread cause flags) EAGAIN (List.range' 1 511) fun x => x
  if A.allows x w choice then choice else A.usual x w
  if cause.call == .mremap then .of (cause.arg 0) (cause.arg 1) else nowhere
  let away := fun (x : State) => grantsOutside ⟨x.startBrk / pageBytes - mapped, 2 * mapped + 1⟩
  let handOver := fun (s : Settlement) (x : MmState) =>
  let place := fun x w => usualPlace x (if away x (usualPlace x w) then w else w.withoutHint)
  let q := PageRange.span p.first (min stop (p.find (← getMm).sealed.get))
  let reserves := fun (c : SyscallArgs) => c.mapsZeros && c.arg 2 == PROT_NONE
  let s := settled x
  let settled := settle A want (← choose (.verdict hint.first hint.count limit))
  let since := past.dropWhile fun y => y.1.calm && !meets page y
  let stop := p.stop - (← choose (.upTo p.count))
  let verdict := A.answer x (want x.mm) choice
  let within := fun (x : State) (w : AllocRequest) =>
  let x ← get
  let x ← getModifyState fun x => onMm (handOver (settled x)) x
  match s.verdict, s.pages with
  match ← allocateAt A (fun _ => w) give with
  p.countP fun page => (x.pages.get page).any (!x.touched.get ·.frame)
  pages : Option PageRange
  releaseFileMaps (← getModifyMm fun x => splitStack q (liftStack q.contains (unmap q x))) q
  since.head?.any (gave page cause.like) && (cause.call != .mprotect
  usual : State → AllocRequest → AllocVerdict
  usual := usualPlace
  usual := usualPlace
  verdict : AllocVerdict
  x.locksNew || (cause.call == .mmap && has (cause.arg 3) MAP_LOCKED)
  { allows x w v := within x w && linuxAllows x w v && (away x v || w.growsInDoubt x.mm)
  | (.growStack _, _), ends => ends
  | (.map cause _ _ _ _, pages) | (.modify cause _, pages) =>
  | (.map cause _ removed _ _, pages) =>
  | (.map cause _ removed _ _, pages), ends =>
  | (w, _) => (w.place 0).contains page
  | (w, _), ends => addEnds (w.place 0) ends
  | .allow _, none => pure (.refused x.mm none)
  | .allow _, some p => do
  | .allow first => !p.contains first
  | .faultIn _ => .faultIn
  | .faultIn used =>
  | .granted _ _ => pure ()
  | .growStack _ => .stack
  | .growStack gained =>
  | .growStack gained => (gained.count, 0)
  | .growStack gained => gained.count
  | .growStack gained => gained.count != 0 && !x.mustGrowTo gained.first
  | .map _ _ p _ _ | .unmap _ p => p
  | .map _ moved removed new _ =>
  | .map c _ _ _ _ => c.call == .brk || (c.call == .mmap && has (c.arg 2) PROT_READ)
  | .map cause _ _ _ _ | .unmap cause _ | .modify cause _ | .thread cause _ => .call cause.call
  | .map cause _ _ new _ =>
  | .map cause _ removed new room =>
  | .map cause moved removed new room => .map cause moved removed ⟨0, new.count⟩ room
  | .modify c _ => c.call == .mmap || (c.call == .mprotect && has (c.arg 2) PROT_READ)
  | .modify cause p =>
  | .modify cause p =>
  | .modify cause p => if has (cause.arg 2) PROT_WRITE then p.count else 0
  | .refuse _ => false
  | .refuse error, _ => do
  | .refused _ error => failRefused usual others error
  | .thread _ _ => true
  | .unmap _ _ | .modify _ _ | .thread _ _ => (0, 0)
  | .unmap cause _ => cause.call != .mremap
  | [] => loaded
  | _ => 0
  | _ => false
  | _ => false
  | _ => false
  | _ => nowhere
  | _ => true
  | granted (old : MmState) (pages : PageRange)
  | none =>
  | refused (old : MmState) (error : Option Errno)
  | some room => room.isAnywhere && (x.takesHint cause nowhere new room
  | w => w
  | w => w.removed
  | y :: past =>
  ⟨verdict, (want x.mm).outcome x verdict⟩
-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-! ## Allocators -/
/-! ## Asking -/
/-! The allocator, a parameter of the model that places or refuses each request for memory, and how
/-- A grant, at a place outside `p`. -/
/-- Add the page below `p` and its last page. -/
/-- Advice that a mapping keeps, so it may split one. -/
/-- An arbitrary `choice` stands if it is allowed. -/
/-- Any call may be refused, and any place chosen that Linux may choose. -/
/-- Apply `give` if the allocator grants `w`, or fail. -/
/-- Ask, and hand over in the same step. What is granted but does not fit fails with no notice. -/
/-- Both are `brk`, or give the same rights, by `mprotect` or to zeros with the same flags. -/
/-- Fail unless the allocator allows a new thread or process. -/
/-- Fail unless the allocator allows the call. -/
/-- Fail with the allocator's error if it is in `others`, and otherwise with `usual`. -/
/-- For a call that changes no mapping and may unlock the space on its way. -/
/-- For pages that may go elsewhere in `room`, and remove none. -/
/-- For pages whose place is given. -/
/-- Grants what `needsOnlyRoom` within bounds on the pages mapped, on what one call `commits` and
/-- How many pages may be the last of a mapping, other than of one that ends as it was loaded. -/
/-- How requests for memory are answered. Answers may depend on the past, through `allocHistory`. -/
/-- It may change what is mapped at the page. -/
/-- It moves nothing, changes no locks elsewhere, and merges no used pages with ones that have no
/-- Linux merges what `cause` gets at the next page with `page`, if the last request that `meets`
/-- Mapping by `mmap` or `brk` that `hasPlace` and is not locked, unmapping other than by `mremap`,
/-- One step of `endsOf`. A request may split mappings at its edges, even if refused. New pages are
/-- Private zeros that are not droppable. -/
/-- Refuses only if a total would pass its limit, in pages, or room is not sure. It prefers places
/-- Remove the pages before some page, the first sealed one at the latest. -/
/-- The page was granted to a call that passes the test. -/
/-- The pages that `mremap` starts from. -/
/-- The pages that Linux may weigh against memory and swap for `mmap`, `brk`, `mprotect` or the
/-- The pages that may end a mapping after these requests, newest first. -/
/-- The pages that the call maps may be locked. -/
/-- What comes of a request in one state. -/
/-- What it adds to `mapped` and `resident`. -/
/-- Where it may split a mapping, even if it is refused. -/
/-- Where Linux may choose, it surely finds room. A given place is from `lowestPage` up: a growing
/-- With the memory as it was when the allocator was asked. -/
@[expose] public section
`mprotect` of `movable` pages or to read only, growing a whole stack, `clone`, or the first request
`page` was a `like` grant and all since are `calm`. For `mprotect`, both pages were mapped together
abbrev grantOrFail (w : AllocRequest) (usual : Errno) (others : List Errno)
are not counted. -/
as zeros without rights, and nothing else has met them. -/
away from the heap, even against a hint that Linux takes. Tables, caches and buffers of the kernel
calls ask it. -/
def addEnds (p : PageRange) (ends : List Nat) : List Nat :=
def allocate (hint : PageRange) (limit : Option Nat) (want : MmState → AllocRequest)
def allocateAt (want : MmState → AllocRequest) (give : MmState → MmState) : M AllocResult :=
def allocateIn (cause : SyscallArgs) (moved new : PageRange) (room : Option PageRange)
def Allocator.answer (A : Allocator) (x : State) (w : AllocRequest) (choice : AllocVerdict) :
def Allocator.any : Allocator where
def Allocator.grantingUpTo (mapped committed mappings : Nat) : Allocator where
def Allocator.limited (mapped resident : Nat) : Allocator :=
def AllocRequest.calm : AllocRequest → Bool
def AllocRequest.commits : AllocRequest → Nat
def AllocRequest.cost (x : MmState) : AllocRequest → Nat × Nat
def AllocRequest.growsInDoubt (x : MmState) : AllocRequest → Bool
def AllocRequest.needsOnlyRoom (x : MmState) : AllocRequest → Bool
def AllocRequest.purpose : AllocRequest → AllocPurpose
def AllocRequest.refusal (x : MmState) (w : AllocRequest) (error : Errno) : Notice :=
def AllocRequest.removed : AllocRequest → PageRange
def AllocRequest.splits : AllocRequest → PageRange
def AllocRequest.withoutHint : AllocRequest → AllocRequest
def askAllocator (cause : SyscallArgs) (p : PageRange) (usual : Errno) (others : List Errno) :
def askAndVisit (cause : SyscallArgs) (usual : Errno) (others : List Errno) (p : PageRange) :
def endsAfter : AllocRequest × Option PageRange → List Nat → List Nat
def endsOf (loaded : List Nat) : List (AllocRequest × Option PageRange) → List Nat
def failRefused {α : Type} (usual : Errno) (others : List Errno) (error : Option Errno) : M α :=
def gave (page : Nat) (test : SyscallArgs → Bool) : AllocRequest × Option PageRange → Bool
def grantsOutside (p : PageRange) : AllocVerdict → Bool
def isPrivateZeros (flags : U64) : Bool := has flags MAP_ANONYMOUS && !has flags MAP_SHARED
def joins (page : Nat) (past : List (AllocRequest × Option PageRange)) (cause : SyscallArgs) :
def lastingAdvice : List Nat :=
def mayStart (cause : SyscallArgs) (flags : U64) : M Unit :=
def meets (page : Nat) : AllocRequest × Option PageRange → Bool
def MmState.hasPlace (x : MmState) (cause : SyscallArgs) (removed new : PageRange) :
def MmState.mappingEnds (x : MmState) : Nat :=
def MmState.mapsLocked (x : MmState) (cause : SyscallArgs) : Bool :=
def MmState.untouched (x : MmState) (p : PageRange) : Nat :=
def modifyOrFail (cause : SyscallArgs) (p : PageRange) (others : List Errno)
def settle (want : MmState → AllocRequest) (choice : AllocVerdict) (x : State) : Settlement :=
def SyscallArgs.like (c d : SyscallArgs) : Bool :=
def SyscallArgs.mapsZeros (c : SyscallArgs) : Bool :=
def SyscallArgs.source (cause : SyscallArgs) : PageRange :=
def unmapPrefix (p : PageRange) : M Unit := do
end X86.User.Linux
heap has a page and the `guard` to spare, and a mapping replaces what is there or goes on free
inductive AllocResult
module
namespace X86.User.Linux
of `replaceData`. -/
on `mappingEnds`. -/
one mapping, unless `mremap` brings several, which cannot grow. -/
pages. -/
public import X86User.Linux.Mm.FileMap
public import X86User.Linux.Mm.Placement
rights. -/
stack. A shared `mmap` of a descriptor, even of `/dev/zero`, is left to the world. -/
structure Allocator where
structure Settlement where
variable (A : Allocator)
