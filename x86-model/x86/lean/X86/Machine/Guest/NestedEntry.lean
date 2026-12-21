





































      !c.allowsLarge level || hasReservedType e || e.frame 12 != e.frame level.shift
    accessed := g.accessed && (accessed e || !c.accessedDirty), writableAbove := g.writable }
    cr0.pg := true, cr0.cd := h.cd, pat := h.pat
    cr4 := { r.cr4 with la57 := h.la57, pae := h.pae, pse := h.pse, pge := false, pcide := false }
    dirty := dirty e || !c.accessedDirty, key := 0#4 }
    e.frame cpu.physBits != 0 ||
    efer.lma := h.lma, efer.nxe := h.nxe, inGuest := false }
    else if e.large then
    else memoryType e != 0 || ignoresPat e
    if level == .pt then hasReservedType e
    user := g.user && userExecutable e
    writeBack := memoryType e == writeBackType.toNat, global := false, writable := e.writable
    | _, _ => (level, .page (c.page level e))
    | some lower, false => (lower, .table ⟨e.frame 12, 0, c.writeBack⟩)
  (!readable e && (e.writable || !c.executeOnly || c.takesFlags level e)) ||
  deriving DecidableEq
  e.present && PageEntry.frame (e.setBit cpu.encryptionBit false) cpu.plainBits != 0
  else if c.misconfigured cpu level e then (level, .failed (reserved := true))
  else match level.below, e.large with
  f.cause == .apicPage && f.target.purpose.isPage
  f.writeBack && isRam f.base && !r.onApicAccessPage f.base
  if !c.present e then (level, .failed (reserved := false))
  r.apicPage == some (.host (a / pageBytes))
  { base := e.frame level.shift, type := memoryType e
  { r with
  { writable := g.writable && e.writable, executable := g.executable && executable e
  | .ept _ _ => EptEntry.readable e
  | .ept _ _ => EptEntry.setAccessed e
  | .ept _ _ => EptEntry.setDirty e
  | .ept _ _ => true
  | .ept a _, .ept b _ => a == b
  | .ept root c => .ept root { c with accessedDirty := false }
  | .guest frame _ => frame == x.address / pageBytes && !x.purpose.isTable
  | .host _ => false
  | .npt _ _ _ => e.present
  | .npt _ _ _ => e.setAccessed
  | .npt _ _ _ => e.setDirty
  | .npt _ _ _ => false
  | .npt a _ _, .npt b _ _ => a == b
  | .page _ _ _ | .largePage => true
  | .table => true
  | _ => false
  | _ => false
  | _, _ => false
  | ept (root : PAddr) (controls : EptControls)
  | npt (asid : Bits 32) (controls : NptControls) (host : HostPaging)
  | o => o
-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-! The entries of the second page table, and whose they are. SDM 3C 31.3.2, APM 2 15.25.5. -/
/-! The fields in which an EPT entry differs from other entries. SDM 3C Tables 31-1 to 31-7. -/
/-- Also sets the accessed flag. -/
/-- An access to data or code on the page of the interrupt controller. -/
/-- SDM 3C 31.3.3.1. -/
/-- The entry is present and sets an address bit that memory encryption reserves. APM 2 7.10.1. -/
/-- The entry maps a page in which the walker may set flags without the right to write. -/
/-- The frame can hold a part of the second table. SDM 3C 32.4.6.2. -/
/-- The processor tags both alike, by EPT root or ASID. -/
/-- The registers as the host's paging sees them. -/
/-- What a cached lookup is filed under, with the controls it was made under. -/
@[expose] public section
abbrev NestedFault.reachesApic (f : NestedFault) : Bool :=
def accessed : Bool := e.bit 8
def allowsLarge : Bool := (level == .pd && c.pages2m) || (level == .pdpt && c.pages1g)
def ApicPage.redirects (x : GuestAccess) : ApicPage → Bool
def dirty : Bool := e.bit 9
def executable : Bool := e.bit 2
def executes : Bool := executable e || (c.modeBased && userExecutable e)
def follow : PageLevel × WalkResult :=
def GuestAccessKind.isPage : GuestAccessKind → Bool
def GuestAccessKind.isTable : GuestAccessKind → Bool
def hasReservedType : Bool := [2, 3, 7].contains (memoryType e)
def HostPaging.view (h : HostPaging) (r : Paging) : Paging :=
def ignoresPat : Bool := e.bit 6
def isEpt : NestedOwner → Bool
def meet (g : Permissions) : Permissions :=
def memoryType : Nat := e.field 3 3
def misconfigured : Bool :=
def page : Page :=
def PageEntry.setsReservedAddress (e : PageEntry) (cpu : CpuModel) : Bool :=
def Paging.apicPage (r : Paging) : Option ApicPage := r.space.bind (·.apicPage)
def Paging.asid (r : Paging) : Bits 32 := (r.space.map (·.asid)).getD 0#32
def Paging.onApicAccessPage (r : Paging) (a : PAddr) : Bool :=
def pagingWritable : Bool := e.bit 58
def PhysFrame.holdsNested (f : PhysFrame) (isRam : PAddr → Bool) (r : Paging) : Bool :=
def present : Bool := readable e || e.writable || c.executes e
def readable (e : PageEntry) : NestedOwner → Bool
def readable : Bool := e.bit 0
def sameKey : NestedOwner → NestedOwner → Bool
def setAccessed (e : PageEntry) : NestedOwner → PageEntry
def setAccessed : PageEntry := e.setBit 8 true
def setDirty (e : PageEntry) : NestedOwner → PageEntry
def setDirty : PageEntry := (setAccessed e).setBit 9 true
def shadowStack : Bool := e.bit 60
def takesFlags : Bool := c.pagingWrite && (level == .pt || e.large) && pagingWritable e
def userExecutable : Bool := e.bit 10
def withoutAccessedDirty : NestedOwner → NestedOwner
end EptControls
end EptEntry
end NestedOwner
end X86
inductive NestedOwner
module
namespace EptControls
namespace EptEntry
namespace NestedOwner
namespace X86
open EptEntry
public import X86.Machine.Walk
variable (c : EptControls) (cpu : CpuModel) (level : PageLevel) (e : PageEntry)
variable (e : PageEntry)
