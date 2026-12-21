

















        mayGrowTo]
      simp_all [Buffer.accessible, Buffer.addresses, List.range', AddressSpace.lookup, unreached,
    (inside : y.stackTop / pageBytes ≤ page + launch.stackPages boot.settings)
    (K.reach x).lookup kind la = some a := by
    (List.all_eq_true.1 ok _ (List.mem_map_of_mem (f := (K.space x).lookup b.kind) member))
    (low : page < y.stackLow) : (y.state boot launch).mustGrowTo page := by
    b.addresses (K.reach x) = b.addresses (K.space x) := by
    b.loc (K.reach x) = b.loc (K.space x) := by
    b.pin (K.reach x) = b.pin (K.space x) := by
    exact below k higher.1.2 higher.2
    have loads := v.loads
    if page ≤ k ∧ k < x.stack.low then x.gainedPage k else x.pages.get k := by
    MmState.loadedOrGained, MainStack.pages, PageRange.contains, top, above]
    MmState.stackFloor_le fun q lower mapped => by have := v.stackRoom q mapped lower; omega
    omega
    Option.not_isSome_iff_eq_none.1 fun mapped => by have := v.stackRoom _ mapped low; omega
    pins.all (·.intact (K.reach x)) :=
    ProcessImage.state, PageRange.valid, PageRange.stop, pagesFor, pageBytes, free, MmState.isStack,
    simp only [Bool.and_eq_true, ltb_iff] at higher
    simp only [Launch.mappedPages, stackExpand, pageBytes] at loads ⊢
    simp only [loadable, Launch.valid, Bool.and_eq_true, ltb_iff] at loads
    stackJitter = 8192 ∧ maxPages = 2 ^ 44 ∧ userPages = 2 ^ 35 := by decide
    unfold Launch.stackPages pageBytes; omega
    x.mayGrowTo page = false := by
    x.stackFloor ≤ n := by
  cases e : (K.space x).get (la / pageBytes) <;> simp_all [Kernel.reach]
  cases e : x.pages.get page <;> simp_all [mayGrowTo]
  exact (lookup_reach found).trans found.symm
  generalize (y.state boot launch).stackFloor = floor at *
  grind
  have : taskSize = 2 ^ 47 - 4096 ∧ gibPages = 2 ^ 18 ∧ stackShift = 2 ^ 34 - 4096 ∧
  have := v.low _ (congrArg Option.isSome top)
  have above : (y.stackLow ≤ᵇ page) = false := decide_eq_false (by omega)
  have floor : (y.state boot launch).stackFloor ≤ page - boot.guard :=
  have free : y.pages.get page = none :=
  have high := v.stackHigh
  have limit : launch.stackPages boot.settings ≤ launch.stackLimit.toNat / 4096 := by
  have loaded : frame < y.frames := v.unused.1 _ _ top
  have settings := v.settings
  have some : 0 < launch.mappedPages := by
  have ⟨a, found⟩ := Option.isSome_iff_exists.1
  have ⟨aligned, _, mapped, _⟩ := v.stackSize
  have ⟨frame, top⟩ := v.stack (y.stackLow * 4096) .refl (by omega)
  have ⟨granted, same⟩ := Bool.and_eq_true_iff.1 ok
  have ⟨room, _, _⟩ := Load.roomy v.settings launch
  List.all_eq_true.2 fun p member => intact_reach (List.all_eq_true.1 ok p member)
  next => exact most
  next higher =>
  obtain ⟨a, _ | size, kind⟩ := b
  refine List.foldlRecOn (motive := (· ≤ n)) _ _ (Nat.zero_le _) fun _ most k _ => ?_
  refine List.map_congr_left fun la member => ?_
  rfl
  rw [Buffer.loc, addresses_reach ok, Buffer.loc]
  rw [Buffer.pin, loc_reach ok, Buffer.pin]
  rw [pageBytes, Nat.mul_div_cancel _ (by decide)] at top
  rw [Pin.intact, accessible_reach granted, loc_reach granted, same]
  rwa [Buffer.accessible, addresses_reach ok]
  simp
  simp [MmState.surelyFree, MmState.surelyUnmapped, MmState.clearBelowStack, MainStack.limitPages,
  simp only [extendStack, may, PageRange.cover, Table.cover, Table.get]
  simp only [MmState.mustGrowTo, MmState.triesToGrow, MmState.mayGrowTo]
  simp only [Settings.valid, Bool.and_eq_true, leb_iff, pageBytes] at *
  split
  split <;> omega
  Table.ext _ _ fun _ => by simp [Kernel.reach, none]
  unfold AddressSpace.lookup at *
  · cases e : x.pages.get (a.toNat / pageBytes) <;>
  · rfl
-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-! Promised buffers are within reach of the kernel, and the stack grows when it is first used. -/
/-- A new program can grow its stack to any page within `stackPages`. -/
/-- Growing adds the pages from `page` up, with the rights of the lowest, and keeps the others. -/
@[expose] public section
end Linux
end X86.User
module
namespace Linux
namespace X86.User
public import X86User.Proofs.Load
theorem extendStack_pages (may : x.mayGrowTo page) (k) : (extendStack page x).pages.get k =
theorem Kernel.accessible_reach (ok : b.accessible (K.space x)) : b.accessible (K.reach x) := by
theorem Kernel.addresses_reach (ok : b.accessible (K.space x)) :
theorem Kernel.all_intact_reach {pins : List Pin} (ok : pins.all (·.intact (K.space x))) :
theorem Kernel.intact_reach {p : Pin} (ok : p.intact (K.space x)) : p.intact (K.reach x) := by
theorem Kernel.loc_reach (ok : b.accessible (K.space x)) :
theorem Kernel.lookup_reach {kind la a} (found : (K.space x).lookup kind la = some a) :
theorem Kernel.pin_reach (ok : b.accessible (K.space x)) :
theorem Kernel.reach_eq (none : K.ahead x = .const none) : K.reach x = K.space x :=
theorem MmState.mayGrowTo_mapped (mapped : (x.pages.get page).isSome) :
theorem MmState.reached (ok : b.accessible x.pages.space) : x.unreached b = false := by
theorem MmState.stackFloor_le {n} (below : ∀ q, q < x.stack.low → (x.pages.get q).isSome → q < n) :
theorem ProcessImage.Valid.mustGrowTo {y : ProcessImage} {boot f launch} (v : y.Valid boot f launch)
variable {I : Interface} {κ : Type} {K : Kernel I κ} {x : κ} {b : Buffer}
variable {x : MmState} {page : Nat}
