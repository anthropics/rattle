-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import X86Run.Fast.Paging

/-! Translation in a guest, through a held walk of each table. -/
namespace X86.Fast
variable {n : Nat} {cfg : Config n} {σ : Type} [Ram σ] {s : X86Machine n} {i : Fin n}
variable {v : View cfg σ} {la : Bits 64} {acc : Access} {a : Nat}

abbrev Pair := Walk × Option NestedWalk

def nestedOwner (r : Paging) : Option NestedOwner :=
  r.space.bind fun s => s.nested.map fun
    | .ept root c => .ept root c
    | .npt _ c => .npt s.asid c s.host

theorem nestedOwner_eq (r) : nestedOwner r = (NestedWalk.root r).map (·.owner) := by
  unfold nestedOwner NestedWalk.root
  rcases r.space with _ | ⟨_, _ | _ | _, _⟩ <;> rfl

def final (cpu : CpuModel) (r : Paging) (la : Bits 64) (acc : Access) (w : Walk) : Option NestedAccess :=
  if r.cr0.pg then if w.covers r la then (w.nestedAccess cpu r la acc).filter (·.final) else none
  else some ⟨⟨la.toNat, acc, .page true true true, writeBackType⟩, true⟩

def second (isRam : PAddr → Bool) (r : Paging) (x : GuestAccess) : Option NestedWalk → Translation
  | none => GuestTlb.unnestedAddress isRam r x
  | some w =>
    match w.covers x.address && w.settled.isEmpty, w.serves x with
    | true, some page => w.address page isRam r x
    | _, _ => .unmodelled

def through (cpu : CpuModel) (isRam : PAddr → Bool) (r : Paging) (la : Bits 64) (acc : Access) (p : Pair) :
    Option PAddr :=
  (final cpu r la acc p.1).bind fun x =>
    match second isRam r x.target p.2 with
    | .ok a => some a
    | _ => none

def isPage (w : Walk) : Bool := w.result matches .page _

/-- The newest walks that serve the access. Without paging the first is not used. -/
def pair (cpu : CpuModel) (g : GuestTlb) (r : Paging) (la : Bits 64) (acc : Access) : Option Pair :=
  let (owner, low) := (r.owner, la.toNat % 2 ^ r.cr4.linearBits)
  if r.inGuest then
    (if r.cr0.pg then g.linear else [(owner, .root r)]).findSome? fun y =>
      if ((y.2.tag == low >>> y.2.level.shift && isPage y.2 && !y.2.unmarked r acc) || !r.cr0.pg) &&
          y.1 == owner then
        (final cpu r la acc y.2).bind fun x =>
          match nestedOwner r with
          | none => some (y.2, none)
          | some o =>
            (g.nested.find? fun w => w.tag == x.target.address >>> w.level.shift &&
              (w.serves x.target).isSome && w.settled.isEmpty && w.owner == o).map fun w => (y.2, some w)
      else none
  else none

structure Paired (g : GuestTlb) (r : Paging) (p : Pair) : Prop where
  inside : r.inGuest = true
  first : r.cr0.pg = true → (r.owner, p.1) ∈ g.linear
  owner : p.2.map (·.owner) = nestedOwner r
  second : ∀ w, p.2 = some w → w ∈ g.nested

theorem pair_sound {cpu g r p} (h : pair cpu g r la acc = some p) : Paired g r p := by
  simp only [pair, Option.ite_none_right_eq_some, Bool.and_eq_true] at h
  obtain ⟨y, member, found⟩ := List.exists_of_findSome?_eq_some h.2
