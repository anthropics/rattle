























        && if room.isAnywhere then found new.count else gibPages ≤ᵇ first))
        lastFit fits (x.stack.mmapBase - new.count)
      && !x.roomBetween x.stack.legacyBase (first + count - 1) count)
      && (first == new.first || raised || (!x.takesHint cause moved new room
      else if room.isAnywhere && (x.roomBelowBase new.count || !fits (upFrom low)) then
      else upFrom low
      if w.barred x.mm || x.takesHint cause moved new room then new.first
      w.inRoom p && w.fits x p && w.sparesGap x p && !w.barred x.mm
      x.mayFind first count || (x.isHigh new && x.mayFindHigh first count)
      || (moved.first == hint.first && x.surelyUnmapped (x.boot.lowestPage - 1)))
      || p.first <ᵇ x.stackFloor || !x.clearBelowStack x.stack.low
    !searched || !x.isStack x.stack.low || p.disjoint (.span (x.stack.low - gap) x.stack.low)
    && (moved.count == 0
    && lastFit (fun k => (x.pages.get (p.first + k - 1)).isSome) p.count == 0
    && new.toList.all fun page => old.any (·.contains page) || (x.pages.get page).isNone
    && x.maybeMapped.all (·.disjoint p)
    (some (w.place first)).filter fun p =>
    (w.outcome x v).isSome
    if fits first then .allow first else .refuse ENOMEM
    let first :=
    let fits := fun page => (w.outcome x (.allow page)).isSome
    let found := fun count =>
    let gap := x.boot.guard + if cause.call == .brk then 1 else 0
    let low := if room.isAnywhere then x.stack.legacyBase else gibPages
    let raised := 0 <ᵇ new.first && new.first <ᵇ first && first ≤ᵇ x.boot.lowestPage
    let searched := cause.call == .brk || (room.isSome && p.first != moved.first)
    let stop := room.stop - new.count + 1
    let upFrom := fun low => stop - lastFit (fun k => fits (stop - k)) (stop - low)
    match fits (page + 1) with
    | false => lastFit fits page
    | true => page + 1
    || (x.stack.legacyBase ≤ᵇ first && !x.roomBelowBase count
    || p.count == 0 || (x.inSpace p && !p.toList.any x.surelyFree)
  (first + count ≤ᵇ x.stack.mmapBase && !x.roomBetween (first + 1) x.stack.mmapBase count)
  if low <ᵇ userPages then x.stack.low - x.boot.guard else maxPages
  lastFit (fun k => x.roomAt ⟨low + (k - 1) * size, size⟩) slots != 0
  let p := PageRange.span (hint.first + moved.count) (hint.stop + if padded then slack else 0)
  let padded := cause.call == .mmap && !has (cause.arg 3) MAP_ANONYMOUS
  let size := count + slack
  let slots := (min high (x.roomEnd low) - low) / size
  match w with
  match w, v with
  p.stop ≤ᵇ min room.stop (x.roomEnd hint.first) && x.roomAt p
  p.valid && x.boot.lowestPage ≤ᵇ p.first
  userPages ≤ᵇ first || !x.roomBetween userPages (maxPages - userPages) count
  x.inSpace new
  x.roomBetween (4 * gibPages) x.stack.mmapBase count
  | .allow first =>
  | .map _ _ _ _ (some room) => room.first ≤ᵇ p.first && p.stop ≤ᵇ room.stop
  | .map _ _ _ new (some _) => ⟨first, new.count⟩
  | .map _ _ _ p none | .unmap _ p | .modify _ p | .growStack p | .faultIn p => p
  | .map _ moved removed _ _ => x.sealedIn moved || x.sealedIn removed
  | .map _ moved removed new _ => x.fits (if p.first == new.first then [moved, removed] else []) p
  | .map cause moved _ _ room =>
  | .map cause moved _ new (some room) =>
  | .map cause moved _ new (some room), .allow first =>
  | .modify cause _ => ![Sysno.mprotect, .mseal, .mlock, .mlock2, .munlock].contains cause.call
  | .modify cause p => cause.call == .mprotect && x.sealedIn p
  | .refuse _ => none
  | .succ page =>
  | .thread _ _ => nowhere
  | .unmap _ p => x.sealedIn p
  | .zero => 0
  | _ => .allow 0
  | _ => false
  | _ => true
  | _ => true
  | _ => true
  | _, _ => true
-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-! ## The search for room -/
/-! Where a request for memory may go, and how Linux looks for room. -/
/-- `count` pages surely fit between `low` and `high`. -/
/-- A mapping needs free pages. Changing rights, seals or locks fails on `surelyFree` ones. -/
/-- A seal is in the way. -/
/-- After a hint past 47 bits, the search down starts at most 128 TiB below the end. -/
/-- Each page of `new` is free or in `old`. -/
/-- Linux may refuse, or place a mapping where it fits: at `new`, up to `lowestPage` if it raises a
/-- Linux takes a hint that has room, with `slack` for a file. Pages that grow stay if there is room
/-- Linux takes the highest room below `mmapBase`, or else the lowest from `legacyBase` up. A place
/-- The further pages that a search may need, for alignment. -/
/-- The highest place that fits up to `page`, or zero. -/
/-- The hint if it must be taken, or else the first place that fits in the order of a search with
/-- The pages are free, outside `maybeMapped` and from `lowestPage` up. -/
/-- The pages for a request, given the choice `first`. With no `room` there is no choice. -/
/-- The pages given, if allowed, in the room, fitting, clear of the gap and not `barred`. -/
/-- The search down surely succeeds, even if it skips the first 4 GiB (`MAP_ABOVE4G`). -/
/-- Where Linux searches for room it keeps the gap below the stack free, and for the heap a page
/-- Where room from `low` up ends. Below 47 bits, that is `guard` pages below the stack. -/
@[expose] public section
abbrev SyscallArgs.arg (cause : SyscallArgs) (k : Nat) : U64 := cause.args.getD k 0#64
above them, unless their mapping may start below `lowestPage`. -/
def AllocRequest.barred (x : MmState) : AllocRequest → Bool
def AllocRequest.fits (x : State) (p : PageRange) : AllocRequest → Bool
def AllocRequest.inRoom (p : PageRange) : AllocRequest → Bool
def AllocRequest.outcome (x : State) (w : AllocRequest) : AllocVerdict → Option PageRange
def AllocRequest.place (first : Nat) : AllocRequest → PageRange
def AllocRequest.sparesGap (x : State) (p : PageRange) : AllocRequest → Bool
def lastFit (fits : Nat → Bool) : (page : Nat) → Nat
def linuxAllows (x : State) (w : AllocRequest) (v : AllocVerdict) : Bool :=
def MmState.mayFind (x : MmState) (first count : Nat) : Bool :=
def MmState.mayFindHigh (x : MmState) (first count : Nat) : Bool :=
def MmState.roomAt (x : MmState) (p : PageRange) : Bool :=
def MmState.roomBelowBase (x : MmState) (count : Nat) : Bool :=
def MmState.roomBetween (x : MmState) (low high count : Nat) : Bool :=
def MmState.roomEnd (x : MmState) (low : Nat) : Nat :=
def MmState.takesHint (x : MmState) (cause : SyscallArgs) (moved hint room : PageRange) : Bool :=
def slack : Nat := hugePage / pageBytes
def State.fits (x : State) (old : List PageRange) (new : PageRange) : Bool :=
def usualPlace (x : State) (w : AllocRequest) : AllocVerdict :=
end X86.User.Linux
is possible unless the search surely finds room before it. -/
low hint, in the second GiB if there is a limit, or where it may find room. -/
module
more. A mapping at a fixed address may go there. -/
namespace X86.User.Linux
no hint, the first 4 GiB last, or ENOMEM. `upFrom` is the lowest fit from a page up. -/
public import X86User.Linux.Mm.Stack
