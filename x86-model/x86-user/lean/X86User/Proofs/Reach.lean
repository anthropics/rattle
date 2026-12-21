-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
module

public import X86User.Proofs.Load

/-! Promised buffers are within reach of the kernel, and the stack grows when it is first used. -/

@[expose] public section
namespace X86.User
variable {I : Interface} {κ : Type} {K : Kernel I κ} {x : κ} {b : Buffer}

theorem Kernel.lookup_reach {kind la a} (found : (K.space x).lookup kind la = some a) :
    (K.reach x).lookup kind la = some a := by
  unfold AddressSpace.lookup at *
  cases e : (K.space x).get (la / pageBytes) <;> simp_all [Kernel.reach]

theorem Kernel.reach_eq (none : K.ahead x = .const none) : K.reach x = K.space x :=
  Table.ext _ _ fun _ => by simp [Kernel.reach, none]

theorem Kernel.addresses_reach (ok : b.accessible (K.space x)) :
    b.addresses (K.reach x) = b.addresses (K.space x) := by
  refine List.map_congr_left fun la member => ?_
  have ⟨a, found⟩ := Option.isSome_iff_exists.1
    (List.all_eq_true.1 ok _ (List.mem_map_of_mem (f := (K.space x).lookup b.kind) member))
  exact (lookup_reach found).trans found.symm

theorem Kernel.accessible_reach (ok : b.accessible (K.space x)) : b.accessible (K.reach x) := by
  rwa [Buffer.accessible, addresses_reach ok]

theorem Kernel.loc_reach (ok : b.accessible (K.space x)) :
    b.loc (K.reach x) = b.loc (K.space x) := by
  rw [Buffer.loc, addresses_reach ok, Buffer.loc]

theorem Kernel.pin_reach (ok : b.accessible (K.space x)) :
    b.pin (K.reach x) = b.pin (K.space x) := by
  rw [Buffer.pin, loc_reach ok, Buffer.pin]

theorem Kernel.intact_reach {p : Pin} (ok : p.intact (K.space x)) : p.intact (K.reach x) := by
  have ⟨granted, same⟩ := Bool.and_eq_true_iff.1 ok
  rw [Pin.intact, accessible_reach granted, loc_reach granted, same]
  rfl

theorem Kernel.all_intact_reach {pins : List Pin} (ok : pins.all (·.intact (K.space x))) :
    pins.all (·.intact (K.reach x)) :=
  List.all_eq_true.2 fun p member => intact_reach (List.all_eq_true.1 ok p member)

namespace Linux
variable {x : MmState} {page : Nat}

theorem MmState.mayGrowTo_mapped (mapped : (x.pages.get page).isSome) :
    x.mayGrowTo page = false := by
  cases e : x.pages.get page <;> simp_all [mayGrowTo]

theorem MmState.reached (ok : b.accessible x.pages.space) : x.unreached b = false := by
  obtain ⟨a, _ | size, kind⟩ := b
  · rfl
