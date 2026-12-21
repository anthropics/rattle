-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
module

public import X86User.Abi.Commands
public import X86User.Linux.Monad

/-! The table of descriptors. A new one is the lowest free number (`give`), and a close frees it.
That is all for calls that do not overlap. The table changes with requests and replies, but Linux
acts at moments in between, so calls that overlap leave some numbers in doubt. -/

@[expose] public section
namespace X86.User.Linux

/-- The same state, but unknown if it is `lost`. -/
def FdState.unless (s lost : FdState) : FdState := if s == lost then .unknown else s

def FdCall.closes (c : FdCall) (n : Nat) : Bool :=
  match c.work with
  | .closes first count => first ≤ᵇ n && n <ᵇ first + count
  | _ => false

/-- What it holds may be open before the reply. -/
def FdCall.installsEarly (c : FdCall) : Bool :=
  match c.work with
  | .returns | .copies => false
  | _ => c.holds != 0

def FdWork.firstSeen (slots : FdSlots) : FdWork → FdSlots
  | .closes _ _ => .const .free
  | _ => slots

/-- The call may install a descriptor at a number in this state. -/
def FdWork.mayInstall (s : FdState) : FdWork → Bool
  | .replaces _ => true
  | _ => s != .live

/-- It may change the file or mark at the number, which it does not free. -/
def FdWork.alters (n : Nat) : FdWork → Bool
  | .replaces number => n == number
  | .marks first count => first ≤ᵇ n && n <ᵇ first + count
  | _ => false

/-- It does not name the number at which it installs. -/
def FdWork.fillsAny : FdWork → Bool
  | .replaces _ => false
  | _ => true

def FdCall.lost (c : FdCall) (n : Nat) : Bool := c.overtaken.get n != 0

/-- A call that was overtaken `times` at the number shows it as new. That uses up the oldest of
those times, for each call that `fillsAny` and counted them all. -/
def FdCall.excuse (n times : Nat) (c : FdCall) : FdCall :=
  if c.work.fillsAny && times ≤ᵇ c.overtaken.get n then
    { c with overtaken := c.overtaken.set n (c.overtaken.get n - 1) }
  else c

/-- At most `spare` of these numbers are free. -/
def passesOver (slots : FdSlots) (spare first : Nat) : (count : Nat) → Bool
  | .zero => true
  | .succ count =>
    if slots.get first != .free then passesOver slots spare (first + 1) count
    else spare != 0 && passesOver slots (spare - 1) (first + 1) count

namespace FdTable
variable (i : Nat)

/-! ## New numbers -/

def call (t : FdTable) : Option FdCall := t.calls.find? (·.thread == i)

def finish (t : FdTable) : FdTable := { t with calls := t.calls.filter (·.thread != i) }

def changeAll (f : FdSlots → FdSlots) (t : FdTable) : FdTable :=
  { t with slots := f t.slots, calls := t.calls.map fun c => { c with seen := f c.seen } }

/-- The number has been in use. -/
def touch (n : Nat) : FdTable → FdTable := changeAll fun s => s.set n ((s.get n).unless .free)

def install (n : Nat) (t : FdTable) : FdTable := { touch n t with slots := t.slots.set n .live }

/-- Numbers have been given unseen. -/
def forget : FdTable → FdTable := changeAll (·.map (·.unless .free))

def closers (t : FdTable) (n : Nat) : List Nat := (t.calls.filter (·.closes n)).map (·.thread)

/-- More calls are closing the number than its reuses account for. Each frees it at most once. -/
def mayBeClosed (t : FdTable) (n : Nat) : Bool :=
  (t.reused.filter (·.1 == n)).length <ᵇ (t.closers n).length

/-- The call gets `n`, if it may. From `first` on, `n` skips no more numbers that stayed free during
the call than other calls held. It is not live, unless it has changed hands since or a close may
have freed it. -/
def give (first n : Nat) (t : FdTable) : Option FdTable :=
  (t.call i).bind fun c =>
    if !passesOver c.seen c.othersHeld first (n - first) then none
    else if c.lost n then
      some (touch n { t with calls := t.calls.map (·.excuse n (c.overtaken.get n)) })
    else if t.slots.get n != .live then some (install n t)
    else if t.mayBeClosed n then some { touch n t with reused := t.reused ++ [(n, t.closers n)] }
    else none

def giveAll (first : Nat) : List Nat → FdTable → Option FdTable
  | [], t => some (finish i t)
  | n :: rest, t => (give i first n t).bind (giveAll first rest)

/-! ## Closing and replacing -/

/-- Calls under way may have installed a file at a number that is now closed or replaced. -/
def overtake (first count : Nat) (gone : Nat → Bool) (t : FdTable) : FdTable :=
  let times := fun (c : FdCall) n =>
    c.overtaken.get n + (gone n && c.work.mayInstall (t.slots.get n)).toNat
  { t with
    calls := t.calls.map fun c =>
      if c.installsEarly then { c with overtaken := c.overtaken.cover first count (times c) }
      else c }

def replace (n : Nat) (t : FdTable) : FdTable :=
  if (t.call i).any (·.lost n) then touch n t
  else install n (overtake n 1 (fun _ => true) t)

/-- The close by thread `i` accounts for the oldest reuse of each number that names it. -/
def settle (done : List Nat) : List (Nat × List Nat) → List (Nat × List Nat)
  | [] => []
  | r :: rest =>
    if r.2.contains i && !done.contains r.1 then settle (r.1 :: done) rest
    else (r.1, r.2.filter (· != i)) :: settle done rest

/-- A reused number stays. Another is free if the call is `done` and it was not given meanwhile. -/
def close (first count : Nat) (done : Bool) (t : FdTable) (c : FdCall) : FdTable :=
  let spared := (t.reused.filter (·.2.contains i)).map (·.1)
  let after := fun n =>
    if spared.contains n then t.slots.get n
    else if done && c.seen.get n == .free then .free else (t.slots.get n).unless .live
  { overtake first count (!spared.contains ·) t with
    slots := t.slots.cover first count after, reused := settle i [] t.reused }

/-! ## Requests, and copies for a child -/

/-- What a copy for a child can no longer be sure of, given the call `other`. -/
def doubt (t : FdTable) (other c : FdCall) : FdCall :=
  match c.work, other.work with
  | .copies, .closes first count =>
    { c with
      seen := c.seen.cover first count fun n =>
        if t.mayBeClosed n then (c.seen.get n).unless .live else c.seen.get n }
  | .copies, _ => if other.installsEarly then { c with seen := c.seen.map (·.unless .free) } else c
  | _, _ => c

def begin (work : FdWork) (holds : Nat) (t : FdTable) : FdTable :=
  let new : FdCall := ⟨i, work, holds, 0, work.firstSeen t.slots, .const 0⟩
  let u := { t with calls := new :: t.calls }
  let total := (u.calls.map (·.holds)).sum
  { t with
    calls := (t.calls.foldr u.doubt new :: t.calls.map (u.doubt new)).map fun c =>
      { c with othersHeld := max c.othersHeld (total - c.holds) } }

/-- The copy is complete. The descriptor for the child is still to come. -/
def copy (t : FdTable) (c : FdCall) : FdTable := begin i (.copied c.seen) c.holds (finish i t)

def forChild (t : FdTable) : FdSlots :=
  match (t.call i).map (·.work) with
  | some (FdWork.copied slots) => slots
  | _ => .const .unknown

/-! ## Files and marks -/

/-- Unknown unless state, file and mark are sure, whatever the calls under way have done. -/
def steady (t : FdTable) (n : Nat) : FdState :=
  if t.calls.any (·.work.alters n) then .unknown
  else if t.slots.get n == .live then if t.mayBeClosed n then .unknown else .live
  else if t.calls.any (·.installsEarly) then .unknown else t.slots.get n

/-- What has held since `old`, as thread `i` sees it. -/
def since (old t : FdTable) : FdTable :=
  let same := fun n => old.files.gives.get n == t.files.gives.get n
    && old.files.marks.get n == t.files.marks.get n && old.steady n == (finish i t).steady n
  .of (.ofFn fun n => if same n then old.steady n else .unknown) t.files
