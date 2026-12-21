-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
module

public import X86User.Linux.Execve.Loaded
public import X86User.Proofs.Tidy
public import X86Demo.ProofInfra.Proofs.Calls

/-! What the first thread of a loaded process owns and sees. -/

@[expose] public section
namespace X86.User
open Linux
variable {κ ω : Type} {space : AddressSpace} {kind : AccessKind} {la : Nat} {a : PAddr}

/-- A byte that can be executed but not written. -/
def AddressSpace.IsCode (space : AddressSpace) (a : PAddr) : Prop :=
  (∃ la, space.lookup .execute la = some a) ∧ ∀ la, space.lookup .write la ≠ some a

/-- The rights of a thread that is alone. -/
def AddressSpace.footprint (space : AddressSpace) : Footprint where
  stable _ := True
  writable a := ¬ space.IsCode a
  code := space.IsCode

theorem AddressSpace.footprint_valid : space.footprint.Valid :=
  fun _ code => ⟨trivial, fun other => other code⟩

def UserMachine.view (s : UserMachine interface κ) : View interface κ :=
  ⟨s.kernel, s.mem.contents, []⟩

theorem sees_initial {f : Footprint} {m : Contents} {i : Agent Nat} :
    Sees f (.initial m) i m where
  drained _ _ := rfl
  buffered := nofun
  same _ _ := rfl
  copies := nofun

theorem AddressSpace.mapping_of_address (found : space.lookup kind la = some a) :
    ∃ m, space.get (la / pageBytes) = some m ∧ m.frame * pageBytes + la % pageBytes = a :=
  have ⟨m, mapped, e⟩ := Option.map_eq_some_iff.1 found
  ⟨m, Option.eq_some_of_filter_eq_some mapped, e⟩

theorem AddressSpace.address_allowed {m : Mapping} (mapped : space.get (la / pageBytes) = some m)
    (allowed : m.allows kind = true) :
    space.lookup kind la = some (m.frame * pageBytes + la % pageBytes) := by
  rw [lookup, mapped, Option.filter_some, if_pos allowed]
  rfl

theorem AddressSpace.address_refused {m : Mapping} (mapped : space.get (la / pageBytes) = some m)
    (refused : m.allows kind = false) : space.lookup kind la = none := by
  rw [lookup, mapped, Option.filter_some, refused]
  rfl

theorem AddressSpace.allows_write (found : space.lookup .write la = some a) :
    space.footprint.allows .write a :=
  ⟨trivial, fun code => code.2 la found⟩

theorem AddressSpace.allows_execute (apart : space.Apart)
    (found : space.lookup .execute la = some a)
    (fixed : space.lookup .write la = none) : space.footprint.allows .execute a := by
  refine ⟨⟨la, found⟩, fun other written => ?_⟩
  cases apart _ _ _ _ _ found written
  cases fixed.symm.trans written

namespace Linux
variable {s : UserMachine interface State} {boot : Boot} {f : File} {e : Elf} {launch : Launch}
  {i : Option Image} {x : ProcessImage}

theorem WellFormed.spaceApart (w : WellFormed s) (alone : s.kernel.shared = .const false) :
    s.kernel.space.Apart := by
  intro kind kind' la la' a found found'
  have ⟨m, mapped, e⟩ := AddressSpace.mapping_of_address found
  have ⟨m', mapped', e'⟩ := AddressSpace.mapping_of_address found'
  have ⟨y, held, _⟩ := State.held mapped
  have ⟨y', held', _⟩ := State.held mapped'
  unfold pageBytes at *
  have page := (w.privateApart 0 0 _ _ y y' held held' (by omega)).resolve_right
    (by simp [alone])
  omega

/-- The accesses we use in a segment with these flags. Writable code is not run. -/
def usable (writable executable : Bool) : AccessKind → Bool
  | .read => true
  | .write => writable
  | .execute => executable && !writable
  | .shadowRead | .shadowWrite => false

theorem ProcessImage.MappedAs.address {writable executable : Bool}
    (grants : x.MappedAs la writable executable) (apart : x.pages.space.Apart)
    (use : usable writable executable kind = true) :
    ∃ a, x.pages.space.lookup kind la = some a ∧ x.pages.space.footprint.allows kind a := by
  have ⟨frame, mapped⟩ := grants
  have mapped : x.pages.space.get _ = _ := congrArg (Option.map _) mapped
