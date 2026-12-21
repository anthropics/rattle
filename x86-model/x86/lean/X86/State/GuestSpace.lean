












    pdptes := [], logRoom := none, refused := none, apicPage := none, sharesMisses := false }
  (executeOnly pages2m pages1g : Bool)
  (fiveLevels accessedDirty shadowStacks writeBack : Bool)
  (lma la57 pae pse nxe cd : Bool)
  (rogpt gmet sss : Bool)
  /-- A separate permission to set flags in the guest's tables. -/
  /-- From the EPT pointer: five levels, accessed and dirty flags, checks of the kernel's shadow
  /-- How many pages may still be logged as dirty, counted at entry, if they are logged. -/
  /-- Read-only guest page tables (ROGPT), the guest-mode execute trap (GMET), which stops the
  /-- Separate execute permissions for user and kernel pages. -/
  /-- The ASID, or on Intel the VPID. -/
  /-- The top entries of PAE paging as last loaded, under EPT. -/
  /-- The use that the second table refused, until the exit is over. -/
  /-- Walks made under other ASIDs may miss `apicPage` too. -/
  /-- What the processor supports. -/
  a.lma == b.lma && a.la57 == b.la57 && a.pae == b.pae
  apicPage : Option ApicPage
  asid : Bits 32
  asid : Bits 32
  code : Bool
  deriving DecidableEq
  deriving DecidableEq
  deriving DecidableEq
  deriving DecidableEq
  deriving DecidableEq
  deriving DecidableEq
  deriving DecidableEq
  eptRoot : Option Nat
  frame : Nat
  host : HostPaging
  kernel from running user pages, and checks of supervisor shadow stacks (SSS). -/
  linear : Option Nat
  logRoom : Option Nat
  modeBased : Bool
  nested : Option NestedPaging
  pagingWrite : Bool
  pat : Bits 64
  pcid : Bits 12
  pdptes : List (Bits 64)
  refused : Option GuestUse
  sharesMisses : Bool
  stacks, and write-back tables. -/
  { asid := 0#32, nested := none, host := ⟨false, false, false, false, false, false, 0#64⟩
  | ept (root : Nat) (controls : EptControls)
  | guest (frame backing : Nat)
  | host (frame : Nat)
  | npt (cr3 : Bits 64) (controls : NptControls)
-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-! The address space of a guest: the ASID of its cached translations and the second page table, if
/-- One use of a guest-physical page: by whom, through which linear page, and whether for code. -/
/-- The host's paging controls, as they were at entry. -/
/-- The page that stands for a guest's interrupt controller, by its number before or after the
/-- The second page table. -/
15.25. -/
@[expose] public section
any, which maps the guest's physical addresses to real ones. SDM 3C 31.1 and 31.3, APM 2 15.16 and
def GuestSpace.blank : GuestSpace :=
def HostPaging.sameMode (a b : HostPaging) : Bool :=
end X86
inductive ApicPage
inductive NestedPaging
module
namespace X86
public import X86.Base.Bits
second table. SDM 3C 32.4, APM 2 15.29.3. -/
structure EptControls where
structure GuestSpace where
structure GuestUse where
structure HostPaging where
structure NptControls where
