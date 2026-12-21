-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
module

public import X86.Config.Config
public import X86.Base.Size
public import X86.State.GuestSpace

/-! Programs use linear (virtual) addresses. Translation maps one to a physical address or
refuses with a page fault. Processors cache translations until told to invalidate them. -/

@[expose] public section
namespace X86

/-! ## Accesses -/

inductive AccessKind
  | read | write | execute | shadowRead | shadowWrite
  deriving DecidableEq

inductive Privilege
  | user
  /-- With the AC flag set, CR4.SMAP does not keep its data accesses from user pages. -/
  | supervisor (ac : Bool)
  /-- A supervisor access the processor makes for itself, such as to a descriptor table. -/
  | implicit
  deriving DecidableEq

structure Access where
  kind : AccessKind
  privilege : Privilege
  /-- The width at which the addresses of its bytes wrap. -/
  width : Size32Up
  deriving DecidableEq

/-- An ordinary write needs a dirty page. A shadow-stack page is dirty already. -/
def Access.needsDirty (a : Access) : Bool := a.kind == .write

def Access.isFetch (a : Access) : Bool := a.kind == .execute
def Access.isShadow (a : Access) : Bool := a.kind == .shadowRead || a.kind == .shadowWrite
def Access.stores (a : Access) : Bool := a.kind == .write || a.kind == .shadowWrite
def Access.isUser (a : Access) : Bool := a.privilege == .user

/-- An address to translate. -/
inductive Lookup
  | linear (la : Bits 64) (acc : Access)
  | physical (a : PAddr) (kind : AccessKind)

def Lookup.linear? : Lookup → Option (Bits 64 × Access)
  | .linear la acc => some (la, acc)
  | .physical _ _ => none

/-! ## Faults in the host's tables for a guest -/

/-- Why a guest-physical address is used. -/
inductive GuestAccessKind
  /-- It is the translation of a linear address, whose page has these permissions in the guest. -/
  | page (user writable executable : Bool)
  /-- As `page`, in a large page and with no second table. -/
  | largePage
  /-- It holds an entry of the guest's page tables. -/
  | table
  /-- No linear address is involved. -/
  | direct
  deriving DecidableEq

structure GuestAccess where
  address : PAddr
  access : Access
  purpose : GuestAccessKind
  /-- The memory type that the guest asks for, as a PAT value. -/
  type : Byte
  deriving DecidableEq

inductive NestedFaultCause
  | notPresent | misconfigured | permissions
  /-- A flag must be set, and the log of dirty pages is full. -/
  | logFull
  /-- A misplaced table, or a misplaced or unflushed controller page: stuck. -/
  | misplaced
  /-- The access is allowed, but is to the page of the guest's interrupt controller. -/
  | apicPage
  /-- The instruction has used up the time that the host allows. -/
  | timedOut
  deriving DecidableEq

