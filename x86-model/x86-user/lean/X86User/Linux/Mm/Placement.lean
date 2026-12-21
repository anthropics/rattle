-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
module

public import X86User.Linux.Mm.Stack

/-! Where a request for memory may go, and how Linux looks for room. -/

@[expose] public section
namespace X86.User.Linux

/-- Each page of `new` is free or in `old`. -/
def State.fits (x : State) (old : List PageRange) (new : PageRange) : Bool :=
  x.inSpace new
    && new.toList.all fun page => old.any (·.contains page) || (x.pages.get page).isNone

/-- A mapping needs free pages. Changing rights, seals or locks fails on `surelyFree` ones. -/
def AllocRequest.fits (x : State) (p : PageRange) : AllocRequest → Bool
  | .map _ moved removed new _ => x.fits (if p.first == new.first then [moved, removed] else []) p
  | .modify cause _ => ![Sysno.mprotect, .mseal, .mlock, .mlock2, .munlock].contains cause.call
    || p.count == 0 || (x.inSpace p && !p.toList.any x.surelyFree)
  | _ => true

/-- The pages for a request, given the choice `first`. With no `room` there is no choice. -/
def AllocRequest.place (first : Nat) : AllocRequest → PageRange
  | .map _ _ _ new (some _) => ⟨first, new.count⟩
  | .map _ _ _ p none | .unmap _ p | .modify _ p | .growStack p | .faultIn p => p
  | .thread _ _ => nowhere

def AllocRequest.inRoom (p : PageRange) : AllocRequest → Bool
  | .map _ _ _ _ (some room) => room.first ≤ᵇ p.first && p.stop ≤ᵇ room.stop
  | _ => true

/-- Where Linux searches for room it keeps the gap below the stack free, and for the heap a page
more. A mapping at a fixed address may go there. -/
def AllocRequest.sparesGap (x : State) (p : PageRange) : AllocRequest → Bool
  | .map cause moved _ _ room =>
    let searched := cause.call == .brk || (room.isSome && p.first != moved.first)
    let gap := x.boot.guard + if cause.call == .brk then 1 else 0
    !searched || !x.isStack x.stack.low || p.disjoint (.span (x.stack.low - gap) x.stack.low)
      || p.first <ᵇ x.stackFloor || !x.clearBelowStack x.stack.low
  | _ => true

abbrev SyscallArgs.arg (cause : SyscallArgs) (k : Nat) : U64 := cause.args.getD k 0#64

/-- A seal is in the way. -/
def AllocRequest.barred (x : MmState) : AllocRequest → Bool
  | .map _ moved removed _ _ => x.sealedIn moved || x.sealedIn removed
  | .unmap _ p => x.sealedIn p
  | .modify cause p => cause.call == .mprotect && x.sealedIn p
  | _ => false

/-- The pages given, if allowed, in the room, fitting, clear of the gap and not `barred`. -/
def AllocRequest.outcome (x : State) (w : AllocRequest) : AllocVerdict → Option PageRange
  | .allow first =>
    (some (w.place first)).filter fun p =>
      w.inRoom p && w.fits x p && w.sparesGap x p && !w.barred x.mm
  | .refuse _ => none

/-! ## The search for room -/

/-- The highest place that fits up to `page`, or zero. -/
def lastFit (fits : Nat → Bool) : (page : Nat) → Nat
  | .zero => 0
  | .succ page =>
    match fits (page + 1) with
    | true => page + 1
    | false => lastFit fits page

/-- The further pages that a search may need, for alignment. -/
def slack : Nat := hugePage / pageBytes

