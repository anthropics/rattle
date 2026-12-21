-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
module

public import X86.Base.Bits

/-! The address space of a guest: the ASID of its cached translations and the second page table, if
any, which maps the guest's physical addresses to real ones. SDM 3C 31.1 and 31.3, APM 2 15.16 and
15.25. -/

@[expose] public section
namespace X86

/-- The host's paging controls, as they were at entry. -/
structure HostPaging where
  (lma la57 pae pse nxe cd : Bool)
  pat : Bits 64
  deriving DecidableEq

def HostPaging.sameMode (a b : HostPaging) : Bool :=
  a.lma == b.lma && a.la57 == b.la57 && a.pae == b.pae

structure EptControls where
  /-- From the EPT pointer: five levels, accessed and dirty flags, checks of the kernel's shadow
  stacks, and write-back tables. -/
  (fiveLevels accessedDirty shadowStacks writeBack : Bool)
  /-- Separate execute permissions for user and kernel pages. -/
  modeBased : Bool
  /-- A separate permission to set flags in the guest's tables. -/
  pagingWrite : Bool
  /-- What the processor supports. -/
  (executeOnly pages2m pages1g : Bool)
  deriving DecidableEq

structure NptControls where
  /-- Read-only guest page tables (ROGPT), the guest-mode execute trap (GMET), which stops the
  kernel from running user pages, and checks of supervisor shadow stacks (SSS). -/
  (rogpt gmet sss : Bool)
  deriving DecidableEq

/-- The second page table. -/
inductive NestedPaging
