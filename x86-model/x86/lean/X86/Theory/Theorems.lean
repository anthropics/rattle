


















      (Fair r.state r.label → Fair q.state q.label)
      cells.values last = final ∧ Performs h accesses) ↔
      Ex86Follows cfg.profile shared s.mem t.mem (ks.filterMap Label.dataAccess)
      h.all (·.2.foreign.outside shared) → Ex86Follows p shared m u h) ∧
      m.Mirrors s → (ex86Memory p).Trace s h t → ∃ u, (x86Memory p).Trace m h u ∧ u.Mirrors t
      q.label = r.label ∧ (∀ t, (q.state t).EqUpToRest (r.state t)) ∧
      TsoAllows (cells.values initial) final accesses)
    ((x86Within small cfg).closed interrupts).Defined (r.state 0) →
    ((∃ h last, (ex86Memory p).Trace (.idle initial) h (.idle last) ∧
    (accesses : Agent π → List (CellAccess cells)) (initial : Contents) (final : Nat → Nat),
    (ls.filterMap Label.access).all (·.2.foreign.outside shared) →
    (machine isa cfg).Le (machine isa { cfg with profile := q })
    (machine isa cfg).Steps s ls t →
    (r : ((x86Within large cfg).closed interrupts).Run),
    (shared : PAddr → Bool), (∀ i, (s.processors.get i).readAhead.all (·.unused shared)) →
    (∀ (u : Memory π) (shared : PAddr → Bool), (x86Memory p).Trace m h u →
    (∀ regs bytes i, small regs bytes i → large regs bytes i) →
    bytes ∈ encodings d i → decodeBytes d bytes = some i
    cells.disjoint →
    d.Extends base → bytes ∈ portableEncodings base i → decodeBytes d bytes = some i
    d.Extends base → encodePortably base i = some bytes → decodeBytes d bytes = some i
    encode d i = some bytes → decodeBytes d bytes = some i
    machine isa cfg s l t ↔ ∃ a, Interp.next isa cfg s a = some (l, t)
    ∀ (s t : Ex86 π), p.allows .partialForwarding → p.allows .nonTemporalStoresReorder →
    ∃ bytes, bytes ∈ portableEncodings base i ∧ encodePortably base i = some bytes
    ∃ ks, Reordered Label.passes ls ks ∧
    ∃ q : ((x86Within small cfg).closed interrupts).Run, q.state 0 = r.state 0 ∧
  ∀ (base : Decode.Dialect) (i : Instr), (∀ d : Decode.Dialect, d.Extends base → i.Encodable d) →
  ∀ (base d : Decode.Dialect) (i : Instr) (bytes : List Byte),
  ∀ (base d : Decode.Dialect) (i : Instr) (bytes : List Byte),
  ∀ (d : Decode.Dialect) (i : Instr) (bytes : List Byte),
  ∀ (d : Decode.Dialect) (i : Instr) (bytes : List Byte),
  ∀ (d : Decode.Dialect) (i : Instr), i.Encodable d → ∃ bytes, encode d i = some bytes
  ∀ (n : Nat) (isa : Isa) (cfg : Config n) (q : Profile), cfg.profile.Le q →
  ∀ (n : Nat) (isa : Isa) (cfg : Config n) (s t : X86Machine n) (l : Label n),
  ∀ (n : Nat) (isa : Isa) (cfg : Config n) (s t : X86Machine n) (ls : List (Label n))
  ∀ (n : Nat) (small large : InstrSet) (cfg : Config n) (interrupts : ApicMessage → Bool)
  ∀ (π : Type) [DecidableEq π] (p : Profile) (cells : Cells)
  ∀ (π : Type) [DecidableEq π] (p : Profile) (m : Memory π) (h : List (Agent π × MemEvent)),
-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-! ## Encoding -/
/-! ## Memory -/
/-! ## The machine -/
/-! The top-level statements. Those about an `isa` hold for every one, so for `x86`, and for every
/-- A larger profile only adds steps. -/
/-- Decoding undoes encoding. -/
/-- Encoding fails only if no bytes decode to the instruction. -/
/-- Every listed encoding decodes to the instruction. A caller that needs a certain length picks
/-- On plain and locked accesses to whole cells, the reference allows just what the machine of
/-- Portable bytes decode to the instruction on either vendor and with more features. -/
/-- Portable encoding fails only if some extension of the base has no bytes for the instruction. -/
/-- The bytes that portable encoding picks decode to the instruction in every dialect that extends
/-- The interpreter takes exactly the steps of the machine. -/
/-- The reference follows a run on any bytes that no `implicit` update or page walk writes, once
/-- The reference follows the memory system on any bytes that no `implicit` update or page walk
/-- With `closed` devices, where the machine within `small` is never stuck, it can follow any run of
@[expose] public section
`unused` at the start. -/
and fairly if that run is fair. -/
configuration, valid or not. Each is proved in `Proofs`, under its name with a lower-case first
def EncodeComplete : Prop :=
def EncodeDecodes : Prop :=
def EncodePortablyComplete : Prop :=
def EncodePortablyDecodes : Prop :=
def EncodingsDecode : Prop :=
def Ex86IsTso : Prop :=
def InterpreterExact : Prop :=
def MemoryIsEx86 : Prop :=
def PortableEncodingsDecode : Prop :=
def ProfileMonotone : Prop :=
def RunsAreEx86 : Prop :=
def SubsetMonotone : Prop :=
end X86.Theorems
letter. -/
loads answered `early`, stores and fences are moved up as `Label.passes` allows. Reading ahead is
module
namespace X86.Theorems
one from the list. -/
public import X86.Encode.Portable
public import X86.Exec.Interp
public import X86.Machine.Fair
public import X86.Model
public import X86.Theory.EqUpToRest
public import X86.Theory.Runs
public import X86.Theory.Tso
Sewell et al. does. -/
the base. -/
the machine within a larger set: the same steps through states equal up to unfinished instructions,
writes. The memory system can do whatever the reference does; both vendors allow the two choices. -/
