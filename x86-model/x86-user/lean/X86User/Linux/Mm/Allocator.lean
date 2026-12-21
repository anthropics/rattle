-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
module

public import X86User.Linux.Mm.FileMap
public import X86User.Linux.Mm.Placement

/-! The allocator, a parameter of the model that places or refuses each request for memory, and how
calls ask it. -/

@[expose] public section
namespace X86.User.Linux

/-- How requests for memory are answered. Answers may depend on the past, through `allocHistory`. -/
structure Allocator where
  /-- The answers that stand if chosen. -/
  allows : State → AllocRequest → AllocVerdict → Bool
  /-- What it gives in place of any other. -/
  usual : State → AllocRequest → AllocVerdict
  /-- Without this, `faultIn` is not asked, and `growStack` only for a probe. -/
  demandPaged : Bool

/-- An arbitrary `choice` stands if it is allowed. -/
def Allocator.answer (A : Allocator) (x : State) (w : AllocRequest) (choice : AllocVerdict) :
    AllocVerdict :=
  if A.allows x w choice then choice else A.usual x w

def MmState.untouched (x : MmState) (p : PageRange) : Nat :=
  p.countP fun page => (x.pages.get page).any (!x.touched.get ·.frame)

/-- What it adds to `mapped` and `resident`. -/
def AllocRequest.cost (x : MmState) : AllocRequest → Nat × Nat
  | .map _ moved removed new _ =>
    (new.count - moved.countP x.mappedSinceExec - removed.countP x.mappedSinceExec, 0)
  | .unmap _ _ | .modify _ _ | .thread _ _ => (0, 0)
  | .growStack gained => (gained.count, 0)
  | .faultIn used =>
    (0, used.countP fun page =>
      (x.pages.get page).any fun m => !x.touched.get m.frame && !x.shared.get m.frame)

/-- Advice that a mapping keeps, so it may split one. -/
def lastingAdvice : List Nat :=
  [MADV_NORMAL, MADV_RANDOM, MADV_SEQUENTIAL, MADV_DONTFORK, MADV_DOFORK, MADV_UNMERGEABLE,
   MADV_HUGEPAGE, MADV_NOHUGEPAGE, MADV_DONTDUMP, MADV_DODUMP, MADV_WIPEONFORK, MADV_KEEPONFORK]

def AllocRequest.removed : AllocRequest → PageRange
  | .map _ _ p _ _ | .unmap _ p => p
  | _ => nowhere

/-- Where it may split a mapping, even if it is refused. -/
def AllocRequest.splits : AllocRequest → PageRange
  | .modify cause p =>
    let spares := cause.call == .mincore
      || (cause.call == .madvise && !lastingAdvice.contains ((cause.arg 2).field 0 32))
      || (cause.call == .mprotect && has (cause.arg 2) PROT_GROWSDOWN)
    if spares then nowhere else p
  | w => w.removed

def AllocRequest.purpose : AllocRequest → AllocPurpose
  | .map cause _ _ _ _ | .unmap cause _ | .modify cause _ | .thread cause _ => .call cause.call
  | .growStack _ => .stack
  | .faultIn _ => .faultIn

def AllocRequest.refusal (x : MmState) (w : AllocRequest) (error : Errno) : Notice :=
  .allocRefused w.purpose (x.mapped + (w.cost x).1) (x.resident + (w.cost x).2) error

/-! ## Allocators -/

/-- Any call may be refused, and any place chosen that Linux may choose. -/
def Allocator.any : Allocator where
  allows := linuxAllows
  usual := usualPlace
  demandPaged := false

/-- A grant, at a place outside `p`. -/
def grantsOutside (p : PageRange) : AllocVerdict → Bool
  | .allow first => !p.contains first
  | .refuse _ => false

def AllocRequest.withoutHint : AllocRequest → AllocRequest
  | .map cause moved removed new room => .map cause moved removed ⟨0, new.count⟩ room
  | w => w

def AllocRequest.growsInDoubt (x : MmState) : AllocRequest → Bool
  | .growStack gained => gained.count != 0 && !x.mustGrowTo gained.first
  | _ => false

/-- Refuses only if a total would pass its limit, in pages, or room is not sure. It prefers places
away from the heap, even against a hint that Linux takes. Tables, caches and buffers of the kernel
are not counted. -/
def Allocator.limited (mapped resident : Nat) : Allocator :=
  let within := fun (x : State) (w : AllocRequest) =>
    (w.cost x.mm).1 ≤ᵇ mapped - x.mapped && (w.cost x.mm).2 ≤ᵇ resident - x.resident
  let away := fun (x : State) => grantsOutside ⟨x.startBrk / pageBytes - mapped, 2 * mapped + 1⟩
  let place := fun x w => usualPlace x (if away x (usualPlace x w) then w else w.withoutHint)
  { allows x w v := within x w && linuxAllows x w v && (away x v || w.growsInDoubt x.mm)
    usual x w := if within x w then place x w else .refuse ENOMEM
    demandPaged := true }

/-- The pages that Linux may weigh against memory and swap for `mmap`, `brk`, `mprotect` or the
stack. A shared `mmap` of a descriptor, even of `/dev/zero`, is left to the world. -/
def AllocRequest.commits : AllocRequest → Nat
  | .map cause _ _ new _ =>
    let flag := has (cause.arg 3)
    let charged := if flag MAP_SHARED then flag MAP_ANONYMOUS else has (cause.arg 2) PROT_WRITE
    if cause.call == .brk || (charged && !flag MAP_NORESERVE) then new.count else 0
  | .modify cause p => if has (cause.arg 2) PROT_WRITE then p.count else 0
  | .growStack gained => gained.count
  | _ => 0

/-- Add the page below `p` and its last page. -/
def addEnds (p : PageRange) (ends : List Nat) : List Nat :=
  [p.first - 1, p.stop - 1].foldl (fun l page => page :: l.erase page) ends

/-- The pages that `mremap` starts from. -/
def SyscallArgs.source (cause : SyscallArgs) : PageRange :=
  if cause.call == .mremap then .of (cause.arg 0) (cause.arg 1) else nowhere

/-- One step of `endsOf`. A request may split mappings at its edges, even if refused. New pages are
one mapping, unless `mremap` brings several, which cannot grow. -/
def endsAfter : AllocRequest × Option PageRange → List Nat → List Nat
  | (.map cause _ removed _ _, pages), ends =>
    let new := pages.getD nowhere
    let old := if cause.source.count <ᵇ new.count then nowhere else cause.source
    let split := addEnds cause.source (addEnds removed ends)
    let brought := (split.filter old.contains).map (· - old.first + new.first)
    addEnds new (brought.filter new.contains ++ split.filter (!new.contains ·))
  | (.growStack _, _), ends => ends
  | (w, _), ends => addEnds (w.place 0) ends

/-- It may change what is mapped at the page. -/
def meets (page : Nat) : AllocRequest × Option PageRange → Bool
  | (.map cause _ removed _ _, pages) =>
    [cause.source, removed, pages.getD nowhere].any (·.contains page)
  | (w, _) => (w.place 0).contains page

/-- It moves nothing, changes no locks elsewhere, and merges no used pages with ones that have no
rights. -/
def AllocRequest.calm : AllocRequest → Bool
  | .map c _ _ _ _ => c.call == .brk || (c.call == .mmap && has (c.arg 2) PROT_READ)
  | .modify c _ => c.call == .mmap || (c.call == .mprotect && has (c.arg 2) PROT_READ)
  | _ => true

/-- The page was granted to a call that passes the test. -/
def gave (page : Nat) (test : SyscallArgs → Bool) : AllocRequest × Option PageRange → Bool
  | (.map cause _ _ _ _, pages) | (.modify cause _, pages) =>
    pages.any (·.contains page) && test cause
  | _ => false

def isPrivateZeros (flags : U64) : Bool := has flags MAP_ANONYMOUS && !has flags MAP_SHARED

/-- Private zeros that are not droppable. -/
def SyscallArgs.mapsZeros (c : SyscallArgs) : Bool :=
  c.call == .mmap && isPrivateZeros (c.arg 3) && !has (c.arg 3) MAP_DROPPABLE
