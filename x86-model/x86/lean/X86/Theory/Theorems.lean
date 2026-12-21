-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
module

public import X86.Model
public import X86.Machine.Fair
public import X86.Exec.Interp
public import X86.Encode.Portable
public import X86.Theory.EqUpToRest
public import X86.Theory.Runs
public import X86.Theory.Tso

/-! The top-level statements. Those about an `isa` hold for every one, so for `x86`, and for every
configuration, valid or not. Each is proved in `Proofs`, under its name with a lower-case first
letter. -/

@[expose] public section
namespace X86.Theorems

/-! ## Memory -/

/-- The reference follows a run on any bytes that no `implicit` update or page walk writes, once
loads answered `early`, stores and fences are moved up as `Label.passes` allows. Reading ahead is
`unused` at the start. -/
def RunsAreEx86 : Prop :=
  ∀ (n : Nat) (isa : Isa) (cfg : Config n) (s t : X86Machine n) (ls : List (Label n))
    (shared : PAddr → Bool), (∀ i, (s.processors.get i).readAhead.all (·.unused shared)) →
    (machine isa cfg).Steps s ls t →
    (ls.filterMap Label.access).all (·.2.foreign.outside shared) →
    ∃ ks, Reordered Label.passes ls ks ∧
      Ex86Follows cfg.profile shared s.mem t.mem (ks.filterMap Label.dataAccess)

/-- The reference follows the memory system on any bytes that no `implicit` update or page walk
writes. The memory system can do whatever the reference does; both vendors allow the two choices. -/
def MemoryIsEx86 : Prop :=
  ∀ (π : Type) [DecidableEq π] (p : Profile) (m : Memory π) (h : List (Agent π × MemEvent)),
    (∀ (u : Memory π) (shared : PAddr → Bool), (x86Memory p).Trace m h u →
      h.all (·.2.foreign.outside shared) → Ex86Follows p shared m u h) ∧
    ∀ (s t : Ex86 π), p.allows .partialForwarding → p.allows .nonTemporalStoresReorder →
      m.Mirrors s → (ex86Memory p).Trace s h t → ∃ u, (x86Memory p).Trace m h u ∧ u.Mirrors t

/-- On plain and locked accesses to whole cells, the reference allows just what the machine of
Sewell et al. does. -/
def Ex86IsTso : Prop :=
  ∀ (π : Type) [DecidableEq π] (p : Profile) (cells : Cells)
    (accesses : Agent π → List (CellAccess cells)) (initial : Contents) (final : Nat → Nat),
    cells.disjoint →
    ((∃ h last, (ex86Memory p).Trace (.idle initial) h (.idle last) ∧
      cells.values last = final ∧ Performs h accesses) ↔
      TsoAllows (cells.values initial) final accesses)

/-! ## The machine -/

/-- A larger profile only adds steps. -/
def ProfileMonotone : Prop :=
