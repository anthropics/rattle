-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
module

public import X86.Virt.Space

/-! The address space that a VMCS describes, and what an exit reports of it. -/

@[expose] public section
namespace X86
open Insn Sem

/-- `supported` is IA32_VMX_EPT_VPID_CAP. SDM 3C 27.6.11, 3D A.10. -/
def Vmcs.space (v : Vmcs) (host : Regs) (supported : Bits 64) : GuestSpace :=
  let pointer : EptPointer := v.get eptPointer
  let controls : EptControls :=
    { fiveLevels := pointer.levels == 5, accessedDirty := pointer.setsFlags
      shadowStacks := pointer.checksShadowStacks
      writeBack := pointer.memoryType == writeBackType.toNat
      modeBased := v.has .modeBasedExecute, pagingWrite := v.has .pagingWrite
      executeOnly := supported.bit EptCapability.executeOnly
      pages2m := supported.bit EptCapability.pages2m
      pages1g := supported.bit EptCapability.pages1g }
  { asid := if v.has .enableVpid then Bits.zext 32 (v.get vpid) else 0#32
    nested := if v.has .ept then some (.ept (PageEntry.frame pointer 12) controls) else none
    host := host.hostPaging, pdptes := guestPdptes.map v.get, refused := none
    sharesMisses := false
    logRoom := if v.has .pml then some (logRoom (v.get pmlIndex)) else none
    apicPage :=
      if v.has .apicAccesses then some (.host ((v.get apicAccess).toNat / pageBytes)) else none }

namespace Virt

/-- A bit that a VMX exit leaves undefined, with its usual value. -/
def usualBit (b : Bool) : Sem Bool := usually .vmxReportsFree b

/-- What an exit saves. SDM 3C 30.3.4. -/
def savedPdptes : Sem VmcsFields := do
  let r := (← regs).paging
  let loose := if ← shows .vmxReportsFree then everyBit else 0#64
  let blur := fun (e : Bits 64) =>
    disturb (loose &&& if e.bit 0 then 0xE00#64 else ~~~1#64) e
  let top ← if r.holdsPdptes then Sem.mapM blur r.guest.pdptes
    else Sem.mapM (fun _ => anyBits 64) Vmcs.guestPdptes
