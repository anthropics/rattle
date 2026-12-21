-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
module

public import X86Demo.ProofInfra.Proofs.Lent
public import X86Demo.ProofInfra.Bytes
public import X86User.Proofs.Reach

/-! Splitting, joining and overwriting bytes at linear addresses. -/

@[expose] public section
namespace X86.User
variable {space : AddressSpace} {f : Footprint} {m : Contents} {kind : AccessKind} {la : Nat}
  {b : Byte} {bytes more : List Byte}

/-! ## Parts -/

theorem PointsTo.nil : PointsTo space f m kind la [] := ⟨nofun⟩

theorem PointsTo.head (h : PointsTo space f m kind la (b :: bytes)) :
    ∃ a, space.lookup kind la = some a ∧ m.get a = b ∧ f.allows kind a :=
  h.byte 0 b rfl

theorem PointsTo.drop (h : PointsTo space f m kind la bytes) (n : Nat) :
    PointsTo space f m kind (la + n) (bytes.drop n) := by
  refine ⟨fun k b found => ?_⟩
  rw [List.getElem?_drop] at found
  rw [Nat.add_assoc]
  exact h.byte (n + k) b found

theorem PointsTo.tail (h : PointsTo space f m kind la (b :: bytes)) :
    PointsTo space f m kind (la + 1) bytes :=
  h.drop 1

theorem PointsTo.left (h : PointsTo space f m kind la (bytes ++ more)) :
    PointsTo space f m kind la bytes := by
  refine ⟨fun k b found => ?_⟩
  have ⟨within, _⟩ := List.getElem?_eq_some_iff.1 found
  exact h.byte k b ((List.getElem?_append_left within).trans found)

theorem PointsTo.take (h : PointsTo space f m kind la bytes) (n : Nat) :
    PointsTo space f m kind la (bytes.take n) := by
  rw [← List.take_append_drop n bytes] at h
  exact h.left

theorem PointsTo.cons {a : PAddr} (found : space.lookup kind la = some a) (value : m.get a = b)
    (allowed : f.allows kind a) (rest : PointsTo space f m kind (la + 1) bytes) :
    PointsTo space f m kind la (b :: bytes) := by
  refine ⟨fun k c at_k => ?_⟩
  cases k with
  | zero =>
    cases at_k
    exact ⟨a, found, value, allowed⟩
  | succ k =>
    rw [Nat.add_comm k, ← Nat.add_assoc]
    exact rest.byte k c at_k

theorem PointsTo.append (first : PointsTo space f m kind la bytes)
    (second : PointsTo space f m kind (la + bytes.length) more) :
    PointsTo space f m kind la (bytes ++ more) := by
  induction bytes generalizing la with
  | nil => exact second
  | cons b bytes ih =>
    have ⟨a, found, value, allowed⟩ := first.head
    rw [List.length_cons, Nat.add_comm _ 1, ← Nat.add_assoc] at second
    exact .cons found value allowed (ih first.tail second)

/-! ## Locations -/

theorem Buffer.loc_eq (x : Buffer) : x.loc space = space.loc x.kind x.start.toNat x.size :=
  List.filterMap_map

theorem AddressSpace.loc_succ {a : PAddr} (found : space.lookup kind la = some a) (size : Nat) :
    space.loc kind la (size + 1) = a :: space.loc kind (la + 1) size :=
  List.filterMap_cons_some found

theorem AddressSpace.mem_loc {a : PAddr} {size : Nat} (inside : a ∈ space.loc kind la size) :
    ∃ k, k < size ∧ space.lookup kind (la + k) = some a := by
  have ⟨x, inRange, found⟩ := List.mem_filterMap.1 inside
  have ⟨k, within, e⟩ := List.mem_range'.1 inRange
  rw [e, Nat.one_mul] at found
  exact ⟨k, within, found⟩

theorem PointsTo.at (h : PointsTo space f m kind la bytes) {k : Nat} (within : k < bytes.length) :
    ∃ a, space.lookup kind (la + k) = some a ∧ f.allows kind a :=
  have ⟨a, found, _, allowed⟩ := h.byte k _ (List.getElem?_eq_getElem within)
  ⟨a, found, allowed⟩

theorem PointsTo.granted {start : U64} (h : PointsTo space f m kind start.toNat bytes) :
    Buffer.accessible ⟨start, bytes.length, kind⟩ space = true := by
  rw [Buffer.accessible, Buffer.addresses, List.all_map, List.all_eq_true]
  intro x inRange
  have ⟨k, within, e⟩ := List.mem_range'.1 inRange
  have ⟨a, found, _⟩ := h.at within
  rw [e, Nat.one_mul]
  exact Option.isSome_of_eq_some found

theorem View.Grants.pin {I κ} {K : Kernel I κ} {v : View I κ} {x pins} (one : v.Grants K [x])
