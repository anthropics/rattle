













      executeOnly := supported.bit EptCapability.executeOnly
      if v.has .apicAccesses then some (.host ((v.get apicAccess).toNat / pageBytes)) else none }
      modeBased := v.has .modeBasedExecute, pagingWrite := v.has .pagingWrite
      pages1g := supported.bit EptCapability.pages1g }
      pages2m := supported.bit EptCapability.pages2m
      shadowStacks := pointer.checksShadowStacks
      writeBack := pointer.memoryType == writeBackType.toNat
     (14, shadow)]).splice 9 page)
     (5, f.executable), (6, user), (7, known), (8, known && !table), (13, acc.isShadow),
    (readsFirst : Option Bool) : Sem (Bits 64) := do
    [(0, read), (1, acc.stores), (2, acc.isFetch), (3, f.readable), (4, writable),
    apicPage :=
    disturb (loose &&& if e.bit 0 then 0xE00#64 else ~~~1#64) e
    else alsoRead (if table then some true else readsFirst)
    else anyBits 3
    else Sem.mapM (fun _ => anyBits 64) Vmcs.guestPdptes
    host := host.hostPaging, pdptes := guestPdptes.map v.get, refused := none
    if advanced then pure (Bits.ofFlags 3 [(0, user), (1, writable), (2, !executable)])
    logRoom := if v.has .pml then some (logRoom (v.get pmlIndex)) else none
    nested := if v.has .ept then some (.ept (PageEntry.frame pointer 12) controls) else none
    sharesMisses := false
    { fiveLevels := pointer.levels == 5, accessedDirty := pointer.setsFlags
  if f.target.purpose == .direct || f.cause == .misconfigured then none else some address
  let acc := f.target.access
  let blur := fun (e : Bits 64) =>
  let checked := pointer.checksShadowStacks && f.cause == .permissions
  let controls : EptControls :=
  let known := f.target.purpose != .direct
  let loose := if ← shows .vmxReportsFree then everyBit else 0#64
  let page ← pageBits (supported.bit EptCapability.advancedReports) f.target.purpose
  let pointer : EptPointer := v.get eptPointer
  let r := (← regs).paging
  let read ← if !acc.stores || (table && pointer.setsFlags) then pure !acc.isFetch
  let shadow ← if checked then pure f.shadow else Virt.usualBit false
  let table := f.target.purpose.isTable
  let top ← if r.holdsPdptes then Sem.mapM blur r.guest.pdptes
  let user ← if modeBased then pure f.user else Virt.usualBit f.user
  let writable ← if acc.isFetch && f.shadow then anyOf true [f.writable] else pure f.writable
  pure ((Bits.ofFlags 64
  pure (Vmcs.guestPdptes.zip top)
  { asid := if v.has .enableVpid then Bits.zext 32 (v.get vpid) else 0#32
  | .largePage | .table | .direct => anyBits 3
  | .page user writable executable =>
  | none => anyBool
  | some false => pure false
  | some true => Virt.usualBit true
-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-! The address space that a VMCS describes, and what an exit reports of it. -/
/-- `supported` is IA32_VMX_EPT_VPID_CAP. SDM 3C 27.6.11, 3D A.10. -/
/-- A bit that a VMX exit leaves undefined, with its usual value. -/
/-- A write that reads its place first may also count as a read. SDM 3C 30.2.1. -/
/-- All but the bits that depend on the instruction. SDM 3C Table 30-7, Intel erratum EMR96. -/
/-- The linear address is reported unless there is none. -/
/-- What an exit saves. SDM 3C 30.3.4. -/
@[expose] public section
def alsoRead : (readsFirst : Option Bool) → Sem Bool
def linear (address : Bits 64) : Option (Bits 64) :=
def pageBits (advanced : Bool) : GuestAccessKind → Sem (Bits 3)
def qualification (pointer : EptPointer) (supported : Bits 64) (modeBased : Bool)
def savedPdptes : Sem VmcsFields := do
def usualBit (b : Bool) : Sem Bool := usually .vmxReportsFree b
def Vmcs.space (v : Vmcs) (host : Regs) (supported : Bits 64) : GuestSpace :=
end NestedFault
end Virt
end X86
module
namespace NestedFault
namespace Virt
namespace X86
open Insn Sem
public import X86.Virt.Space
variable (f : NestedFault)
