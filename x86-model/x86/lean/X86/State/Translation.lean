

























  (pages tables : Option (List (Bits 64)))
  (readable writable executable user : Bool)
  /-- A flag must be set, and the log of dirty pages is full. -/
  /-- A guest starts to run: `dropFailedWalks` and `dropPdptes`. Its other walks then follow the
  /-- A misplaced table, or a misplaced or unflushed controller page: stuck. -/
  /-- A supervisor access the processor makes for itself, such as to a descriptor table. -/
  /-- Addresses whose pages go, and addresses whose cached tables go. -/
  /-- Adds copies of the top entries, as they were loaded. -/
  /-- Adds copies that follow the new EFER.NXE and PAT register. -/
  /-- All that came from one EPT root, or from any. -/
  /-- As `page`, in a large page and with no second table. -/
  /-- Bit 63 of the last entry read, if any. -/
  /-- By the host's tables for a guest. It unwinds like a page fault and then exits. -/
  /-- Copies of the top entries of PAE paging, which the operations above keep. -/
  /-- It holds an entry of the guest's page tables. -/
  /-- It is the translation of a linear address, whose page has these permissions in the guest. -/
  /-- Lookups that failed, or that used an entry not yet marked accessed. -/
  /-- No linear address is involved. -/
  /-- One address of a context, unless its page is global. -/
  /-- One address of the current context (address space), even if its page is global. -/
  /-- One context, except global pages. -/
  /-- The access is allowed, but is to the page of the guest's interrupt controller. -/
  /-- The instruction has used up the time that the host allows. -/
  /-- The memory type that the guest asks for, as a PAT value. -/
  /-- The page is marked for the kernel's shadow stacks. -/
  /-- The width at which the addresses of its bytes wrap. -/
  /-- What a page fault drops when it is raised. -/
  /-- What every entry read allows. `user` is Intel's right to execute user pages. -/
  /-- What is held does not refuse this use again. -/
  /-- Whether 4 MiB pages go. -/
  /-- With the AC flag set, CR4.SMAP does not keep its data accesses from user pages. -/
  access : Access
  address : PAddr
  asids : Asids
  cause : NestedFaultCause
  controls and the APIC page that it enters with. -/
  deriving DecidableEq
  deriving DecidableEq
  deriving DecidableEq
  deriving DecidableEq
  deriving DecidableEq
  deriving DecidableEq
  deriving DecidableEq
  deriving DecidableEq
  deriving DecidableEq
  deriving DecidableEq
  deriving DecidableEq
  globals : Bool
  kind : AccessKind
  nested : NestedReach
  pcid : Option (Bits 12)
  privilege : Privilege
  purpose : GuestAccessKind
  shadow : Bool
  suppressVe : Option Bool
  target : GuestAccess
  type : Byte
  widePages : Bool
  width : Size32Up
  | .all => true
  | .allButZero => asid != 0#32
  | .linear la acc => some (la, acc)
  | .only x => x == asid
  | .physical _ _ => none
  | addPdptes (top : List (Bits 64))
  | all | allButZero
  | apicPage
  | direct
  | dropAll
  | dropAllButGlobal
  | dropFailedWalks
  | dropPdptes
  | faulted (la : Bits 64) (acc : Access)
  | flush (f : TlbFlush)
  | implicit
  | invept (root : Option PAddr)
  | invlpg (la : Bits 64)
  | invpcidAddress (pcid : Bits 12) (la : Bits 64)
  | invpcidContext (pcid : Bits 12)
  | largePage
  | linear (la : Bits 64) (acc : Access)
  | logFull
  | misplaced
  | nested (fault : NestedFault)
  | newControls
  | nothing | guestTables | bothTables
  | notPresent | misconfigured | permissions
  | notPresent | reservedBit | permissions | protectionKey | notEnclave
  | ok (a : PAddr)
  | only (asid : Bits 32)
  | page (user writable executable : Bool)
  | pageFault (cause : PageFaultCause)
  | physical (a : PAddr) (kind : AccessKind)
  | read | write | execute | shadowRead | shadowWrite
  | settle (site : GuestUse)
  | supervisor (ac : Bool)
  | table
  | timedOut
  | unmodelled
  | user
  | vmEntry
-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-! ## Accesses -/
/-! ## Answers to a translation -/
/-! ## Faults in the host's tables for a guest -/
/-! ## Invalidation -/
/-! Programs use linear (virtual) addresses. Translation maps one to a physical address or
/-- A change to the cached translations. -/
/-- A refusal by the second page table. SDM 3C 30.2.1, APM 2 15.25.6. -/
/-- A set of ASIDs, or on Intel VPIDs. The host has 0. -/
/-- An address to translate. -/
/-- An ordinary write needs a dirty page. A shadow-stack page is dirty already. -/
/-- What a flush does to a guest that has a second page table. -/
/-- What to drop in address spaces chosen by ASID. `none` matches everything. -/
/-- Why a guest-physical address is used. -/
@[expose] public section
def Access.isFetch (a : Access) : Bool := a.kind == .execute
def Access.isShadow (a : Access) : Bool := a.kind == .shadowRead || a.kind == .shadowWrite
def Access.isUser (a : Access) : Bool := a.privilege == .user
def Access.needsDirty (a : Access) : Bool := a.kind == .write
def Access.stores (a : Access) : Bool := a.kind == .write || a.kind == .shadowWrite
def Asids.has (asid : Bits 32) : Asids → Bool
def Lookup.linear? : Lookup → Option (Bits 64 × Access)
end X86
inductive AccessKind
inductive Asids
inductive GuestAccessKind
inductive Lookup
inductive NestedFaultCause
inductive NestedReach
inductive PageFaultCause
inductive Privilege
inductive TlbOp
inductive Translation
module
namespace X86
public import X86.Base.Size
public import X86.Config.Config
public import X86.State.GuestSpace
refuses with a page fault. Processors cache translations until told to invalidate them. -/
structure Access where
structure GuestAccess where
structure NestedFault where
structure TlbFlush where
