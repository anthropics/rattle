-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
module

public import X86.Machine.Walk

/-! The entries of the second page table, and whose they are. SDM 3C 31.3.2, APM 2 15.25.5. -/

@[expose] public section
namespace X86

/-- What a cached lookup is filed under, with the controls it was made under. -/
inductive NestedOwner
  | ept (root : PAddr) (controls : EptControls)
  | npt (asid : Bits 32) (controls : NptControls) (host : HostPaging)
  deriving DecidableEq

/-- The registers as the host's paging sees them. -/
def HostPaging.view (h : HostPaging) (r : Paging) : Paging :=
  { r with
    cr0.pg := true, cr0.cd := h.cd, pat := h.pat
    cr4 := { r.cr4 with la57 := h.la57, pae := h.pae, pse := h.pse, pge := false, pcide := false }
    efer.lma := h.lma, efer.nxe := h.nxe, inGuest := false }

def Paging.asid (r : Paging) : Bits 32 := (r.space.map (·.asid)).getD 0#32

def Paging.apicPage (r : Paging) : Option ApicPage := r.space.bind (·.apicPage)

def Paging.onApicAccessPage (r : Paging) (a : PAddr) : Bool :=
  r.apicPage == some (.host (a / pageBytes))

/-- The frame can hold a part of the second table. SDM 3C 32.4.6.2. -/
def PhysFrame.holdsNested (f : PhysFrame) (isRam : PAddr → Bool) (r : Paging) : Bool :=
  f.writeBack && isRam f.base && !r.onApicAccessPage f.base

def GuestAccessKind.isPage : GuestAccessKind → Bool
  | .page _ _ _ | .largePage => true
  | _ => false

def GuestAccessKind.isTable : GuestAccessKind → Bool
  | .table => true
  | _ => false

/-- An access to data or code on the page of the interrupt controller. -/
abbrev NestedFault.reachesApic (f : NestedFault) : Bool :=
  f.cause == .apicPage && f.target.purpose.isPage

def ApicPage.redirects (x : GuestAccess) : ApicPage → Bool
  | .guest frame _ => frame == x.address / pageBytes && !x.purpose.isTable
  | .host _ => false

/-- The entry is present and sets an address bit that memory encryption reserves. APM 2 7.10.1. -/
def PageEntry.setsReservedAddress (e : PageEntry) (cpu : CpuModel) : Bool :=
  e.present && PageEntry.frame (e.setBit cpu.encryptionBit false) cpu.plainBits != 0

/-! The fields in which an EPT entry differs from other entries. SDM 3C Tables 31-1 to 31-7. -/
namespace EptEntry
variable (e : PageEntry)

def readable : Bool := e.bit 0
def executable : Bool := e.bit 2
def memoryType : Nat := e.field 3 3
def ignoresPat : Bool := e.bit 6
def accessed : Bool := e.bit 8
def dirty : Bool := e.bit 9
def userExecutable : Bool := e.bit 10
def pagingWritable : Bool := e.bit 58
def shadowStack : Bool := e.bit 60

def hasReservedType : Bool := [2, 3, 7].contains (memoryType e)

def setAccessed : PageEntry := e.setBit 8 true

/-- Also sets the accessed flag. -/
def setDirty : PageEntry := (setAccessed e).setBit 9 true
