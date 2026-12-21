































      a ∉ new.loc) :
      cases AddressSpace.address_unique found found'
      exact (first.store_outside apart (.inl (Nat.le_refl _))).append rest
      have first := PointsTo.cons found stored allowed .nil
      have later := room.tail.write_before (b := b) apart found'
      have rest := ih (h.tail.write_before apart found') later (Nat.le_of_succ_le_succ fits)
      have stored : (m.write [(a, b)]).get a = b := (m.get_set' a a b).trans (if_pos rfl)
      have ⟨a', found', _⟩ := room.head
      have ⟨a, found, _, allowed⟩ := h.head
      m'.get a = m.get a) :
      rw [AddressSpace.store_cons found']
    (allowed : f.allows kind a) (rest : PointsTo space f m kind (la + 1) bytes) :
    (apart : space.Apart) (found : space.lookup .write la = some a) :
    (apart : space.Apart) (outside : la + bytes.length ≤ start ∨ start + more.length ≤ la) :
    (fits : bytes.length ≤ old.length) :
    (found : space.lookup kind la = some a) (found' : space.lookup kind' la = some a') :
    (inside : a ∈ space.loc kind la bytes.length) : f.allows kind a := by
    (Option.eq_some_of_filter_eq_some mapped')
    (outside : ∀ k a, k < bytes.length → space.lookup kind (la + k) = some a → f.allows kind a →
    (rest : v.Intact K pins) : v.Intact K (x.pin (K.space v.kernel) :: pins) :=
    (room : PointsTo space f m .write la old) (apart : space.Apart)
    (same : f.Same m seen) :
    (same : ∀ k a, k < bytes.length → space.lookup kind (la + k) = some a → f.allows kind a →
    (second : PointsTo space f m kind (la + bytes.length) more) :
    (space.loc .read la bytes.length).map seen.get = bytes := by
    (space.loc kind la bytes.length).map m.get = bytes := by
    a = a' := by
    Buffer.accessible ⟨start, bytes.length, kind⟩ space = true := by
    cases at_k
    cases List.mem_singleton.1 inside
    cases old with
    exact .cons found value allowed (ih first.tail second)
    exact rest.byte k c at_k
    exact ⟨a, found, value, allowed⟩
    f.Writes (space.loc .write la bytes.length) :=
    have := apart _ _ _ _ _ found found'
    have := apart _ _ _ _ a found found'
    have ⟨a, found, value, _⟩ := h.head
    have ⟨a, found, value, allowed⟩ := first.head
    have ⟨j, within', found'⟩ := AddressSpace.mem_loc (mem_of_zip inside)
    omega
    omega
    PointsTo space f (m.write [(a, b)]) kind (la + 1) bytes :=
    PointsTo space f (m.write new) kind la bytes :=
    PointsTo space f (space.store m la bytes) kind la (bytes ++ old.drop bytes.length) := by
    PointsTo space f (space.store m start more) kind la bytes :=
    PointsTo space f m kind (la + 1) bytes :=
    PointsTo space f m kind (la + n) (bytes.drop n) := by
    PointsTo space f m kind la (b :: bytes) := by
    PointsTo space f m kind la (bytes ++ more) := by
    PointsTo space f m kind la (bytes.take n) := by
    PointsTo space f m kind la bytes := by
    PointsTo space f m' kind la bytes := by
    rw [Contents.get_write, written_outside (outside k a within found allowed)]
    rw [List.length_cons, AddressSpace.loc_succ found, List.map_cons, value, ih h.tail]
    rw [List.length_cons, Nat.add_comm _ 1, ← Nat.add_assoc] at second
    rw [Nat.add_comm k, ← Nat.add_assoc]
    space.loc kind la (size + 1) = a :: space.loc kind (la + 1) size :=
    space.store m la (b :: bytes) = space.store (m.write [(a, b)]) (la + 1) bytes := by
    | cons c old =>
    | nil => cases fits
    ∃ a, space.lookup kind (la + k) = some a ∧ f.allows kind a :=
    ∃ a, space.lookup kind la = some a ∧ m.get a = b ∧ f.allows kind a :=
    ∃ k, k < size ∧ space.lookup kind (la + k) = some a := by
  Bool.and_eq_true_iff.2 ⟨Buffer.pin_intact.trans (Bool.and_eq_true_iff.1 one).1, rest⟩
  cases (Option.eq_some_of_filter_eq_some mapped).symm.trans
  cases found.symm.trans found'
  cases k with
  exact allowed
  exact e.symm.trans e'
  exact h.byte (n + k) b found
  exact h.byte k b ((List.getElem?_append_left within).trans found)
  exact h.left
  exact h.values
  exact Option.isSome_of_eq_some found
  exact ⟨a, found, (same k a within found allowed).trans value, allowed⟩
  exact ⟨k, within, found⟩
  fun _ inside => (h.allows inside).2
  h.byte 0 b rfl
  h.congr fun k a within found allowed => by
  h.drop 1
  h.write_outside fun k a within found _ inside => by
  h.write_outside fun k a' _ found' _ inside => by
  have ⟨a', found', allowed⟩ := h.at within
  have ⟨a, found, _, allowed⟩ := h.byte k _ (List.getElem?_eq_getElem within)
  have ⟨a, found, _⟩ := h.at within
  have ⟨a, found, value, allowed⟩ := h.byte k b at_k
  have ⟨k, within, e⟩ := List.mem_range'.1 inRange
  have ⟨k, within, e⟩ := List.mem_range'.1 inRange
  have ⟨k, within, found⟩ := AddressSpace.mem_loc inside
  have ⟨within, _⟩ := List.getElem?_eq_some_iff.1 at_k
  have ⟨within, _⟩ := List.getElem?_eq_some_iff.1 found
  have ⟨x', mapped', e'⟩ := Option.map_eq_some_iff.1 found'
  have ⟨x, inRange, found⟩ := List.mem_filterMap.1 inside
  have ⟨x, mapped, e⟩ := Option.map_eq_some_iff.1 found
  induction bytes generalizing la with
  induction bytes generalizing la with
  induction bytes generalizing m la old with
  intro x inRange
  List.filterMap_cons_some found
  List.filterMap_map
  refine ⟨fun k b at_k => ?_⟩
  refine ⟨fun k b found => ?_⟩
  refine ⟨fun k b found => ?_⟩
  refine ⟨fun k c at_k => ?_⟩
  rfl
  rw [Buffer.accessible, Buffer.addresses, List.all_map, List.all_eq_true]
  rw [e, Nat.one_mul]
  rw [e, Nat.one_mul] at found
  rw [List.getElem?_drop] at found
  rw [List.map_congr_left fun a inside => same a (h.allows inside)]
  rw [Nat.add_assoc]
  rw [store, List.length_cons, loc_succ found]
  rw [← List.take_append_drop n bytes] at h
  {b : Byte} {bytes more : List Byte}
  | cons b bytes ih =>
  | cons b bytes ih =>
  | cons b bytes ih =>
  | nil => exact h
  | nil => exact second
  | nil => rfl
  | succ k =>
  | zero =>
  ⟨a, found, allowed⟩
-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-! ## Locations -/
/-! ## Parts -/
/-! ## Writes -/
/-! Splitting, joining and overwriting bytes at linear addresses. -/
/-- A store replaces the first `bytes.length` of the old bytes. -/
@[expose] public section
end X86.User
module
namespace X86.User
public import X86Demo.ProofInfra.Bytes
public import X86Demo.ProofInfra.Proofs.Lent
public import X86User.Proofs.Reach
theorem AddressSpace.address_unique {kind' : AccessKind} {a a' : PAddr}
theorem AddressSpace.loc_succ {a : PAddr} (found : space.lookup kind la = some a) (size : Nat) :
theorem AddressSpace.mem_loc {a : PAddr} {size : Nat} (inside : a ∈ space.loc kind la size) :
theorem AddressSpace.store_cons {a : PAddr} (found : space.lookup .write la = some a) :
theorem Buffer.loc_eq (x : Buffer) : x.loc space = space.loc x.kind x.start.toNat x.size :=
theorem PointsTo.allows (h : PointsTo space f m kind la bytes) {a : PAddr}
theorem PointsTo.append (first : PointsTo space f m kind la bytes)
theorem PointsTo.at (h : PointsTo space f m kind la bytes) {k : Nat} (within : k < bytes.length) :
theorem PointsTo.congr {m' : Contents} (h : PointsTo space f m kind la bytes)
theorem PointsTo.cons {a : PAddr} (found : space.lookup kind la = some a) (value : m.get a = b)
theorem PointsTo.drop (h : PointsTo space f m kind la bytes) (n : Nat) :
theorem PointsTo.granted {start : U64} (h : PointsTo space f m kind start.toNat bytes) :
theorem PointsTo.head (h : PointsTo space f m kind la (b :: bytes)) :
theorem PointsTo.left (h : PointsTo space f m kind la (bytes ++ more)) :
theorem PointsTo.nil : PointsTo space f m kind la [] := ⟨nofun⟩
theorem PointsTo.seen {seen : Contents} (h : PointsTo space f m .read la bytes)
theorem PointsTo.store {old : List Byte} (h : PointsTo space f m kind la old)
theorem PointsTo.store_outside {start : Nat} (h : PointsTo space f m kind la bytes)
theorem PointsTo.tail (h : PointsTo space f m kind la (b :: bytes)) :
theorem PointsTo.take (h : PointsTo space f m kind la bytes) (n : Nat) :
theorem PointsTo.values (h : PointsTo space f m kind la bytes) :
theorem PointsTo.write_before {a : PAddr} (h : PointsTo space f m kind (la + 1) bytes)
theorem PointsTo.write_outside {new : Bytes} (h : PointsTo space f m kind la bytes)
theorem PointsTo.writes (h : PointsTo space f m .write la bytes) :
theorem View.Grants.pin {I κ} {K : Kernel I κ} {v : View I κ} {x pins} (one : v.Grants K [x])
variable {space : AddressSpace} {f : Footprint} {m : Contents} {kind : AccessKind} {la : Nat}
