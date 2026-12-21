

























    (!p.checksShadowStacks || offers EptCapability.shadowStacks) &&
    (!p.setsFlags || offers EptCapability.flags) &&
    ([(4, EptCapability.fourLevels), (5, EptCapability.fiveLevels)].lookup p.levels).any offers &&
    (f.field, .ofHalves (x.capability (if x.hasTrueMsrs then f.trueMsr else f.msr)))) ++
    (x.controls.lookup d.field).any (·.allowed.bit d.bit)
    c.aligned 12 (p &&& ~~~bitsBelow 8)
   (functionControls, ⟨0#64, x.capability VmxMsr.functions⟩),
   (secondaryExitControls, ⟨0#64, x.capability VmxMsr.secondaryExit⟩)]
   (tertiary, [.tertiary]), (secondaryExit, [.secondaryExit])]
   (tertiaryControls, ⟨0#64, x.capability VmxMsr.tertiary⟩),
   ⟨exitControls, 0x483, 0x48F, 0x36DFF#64⟩, ⟨entryControls, 0x484, 0x490, 0x11FF#64⟩]
  !c.hasQuirk .amdRegisters && VmxMsr.basic ≤ᵇ index.toNat && index.toNat ≤ᵇ VmxMsr.secondaryExit
  ((s.required &&& ~~~v) ||| (v &&& ~~~s.allowed)) &&& checked == 0#64
  ([(0, EptCapability.uncached), (6, EptCapability.writeBack)].lookup p.memoryType).any offers &&
  (c :: (VmxControl.activators.lookup c.field).getD []).all fun d =>
  (Default1Field.all.map fun f =>
  (field msr trueMsr : Nat)
  (required allowed : Bits 64)
  [(secondary, [.secondary]), (eptVpid, [.ept, .enableVpid]), (functions, [.functions]),
  [(secondaryControls, .ofHalves (x.capability VmxMsr.secondary)),
  [⟨pinControls, 0x481, 0x48D, 0x16#64⟩, ⟨primaryControls, 0x482, 0x48E, 0x401E172#64⟩,
  Bits.zext 32704 (image.slice 0 (8 * (x.regionBytes - 8)))
  default1 : Bits 64
  else (VmxMsr.optional.lookup index).all (·.any x.allows)
  if Default1Field.all.any (·.trueMsr == index) then x.hasTrueMsrs
  if v.has .unrestricted then ~~~bitsAt [0, 31] else everyBit
  let offers := c.vmx.eptVpid.bit
-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-! The bits of IA32_VMX_EPT_VPID_CAP. A.10. -/
/-! The MSRs that say what a processor's VMX allows. SDM 3D Appendix A. -/
/-- A field with default1 controls. `msr` reports them all as required, and `trueMsr` only those
/-- An unrestricted guest may clear PE and PG. -/
/-- Each exists if the processor allows one of the controls. -/
/-- Each field of controls. -/
/-- SDM 3C 29.2.1.1. -/
/-- The bits that must be set, and those that may be. -/
/-- The part of an image that lies in the region. -/
@[expose] public section
def advancedReports : Nat := 22
def AllowedBits.admits (s : AllowedBits) (checked v : Bits 64) : Bool :=
def AllowedBits.ofHalves (x : Bits 64) : AllowedBits := ⟨x &&& ~~~high32, x >>> 32⟩
def allows (c : VmxControl) : Bool :=
def basic : Bits 64 := x.capability VmxMsr.basic
def basic : Nat := 0x480
def controls : List (Nat × AllowedBits) :=
def CpuModel.acceptsEptPointer (c : CpuModel) (p : EptPointer) : Bool :=
def CpuModel.describesVmx (c : CpuModel) (index : Bits 32) : Bool :=
def cr0 : AllowedBits := ⟨x.capability VmxMsr.cr0Fixed0, x.capability VmxMsr.cr0Fixed1⟩
def cr0Fixed0 : Nat := 0x486
def cr0Fixed1 : Nat := 0x487
def cr3TargetLimit : Nat := x.misc.field 16 9
def cr4 : AllowedBits := ⟨x.capability VmxMsr.cr4Fixed0, x.capability VmxMsr.cr4Fixed1⟩
def cr4Fixed0 : Nat := 0x488
def cr4Fixed1 : Nat := 0x489
def Default1Field.all : List Default1Field :=
def dualMonitor : Bool := x.basic.bit 49
def emptyInstructions : Bool := x.misc.bit 30
def eptVpid : Bits 64 := x.capability VmxMsr.eptVpid
def eptVpid : Nat := 0x48C
def executeOnly : Nat := 0
def fiveLevels : Nat := 7
def flags : Nat := 21
def fourLevels : Nat := 6
def freeErrorCodes : Bool := x.basic.bit 56
def functions : Nat := 0x491
def hasActivity (state : Nat) : Bool := state == 0 || (state ≤ᵇ 3 && x.misc.bit (5 + state))
def hasCapability (index : Nat) : Bool :=
def hasField (field : Nat) : Bool := x.kept field != 0#64
def hasTrueMsrs : Bool := x.basic.bit 55
def inRegion (image : VmcsImage) : VmcsImage :=
def invept : Nat := 20
def inveptKinds : Nat := 24
def invvpid : Nat := 32
def invvpidKinds : Nat := 40
def memoryType : Nat := x.basic.field 50 4
def misc : Bits 64 := x.capability VmxMsr.misc
def misc : Nat := 0x485
def msrListLimit : Nat := 512 * (x.misc.field 25 3 + 1)
def narrowAddresses : Bool := x.basic.bit 48
def nestedExceptions : Bool := x.basic.bit 58
def optional : List (Nat × List VmxControl) :=
def pages1g : Nat := 17
def pages2m : Nat := 16
def regionBytes : Nat := x.basic.field 32 13
def reportsStringPorts : Bool := x.basic.bit 54
def revision : Bits 31 := x.basic.slice 0 31
def savesLongMode : Bool := x.misc.bit 5
def secondary : Nat := 0x48B
def secondaryExit : Nat := 0x493
def shadowStacks : Nat := 23
def tertiary : Nat := 0x492
def timerRate : Nat := x.misc.field 0 5
def tracesInVmx : Bool := x.misc.bit 14
def uncached : Nat := 8
def Vmcs.checkedInCr0 (v : Vmcs) : Bits 64 :=
def writeBack : Nat := 14
def writesExitFields : Bool := x.misc.bit 29
end EptCapability
end VmxMsr
end VmxSupport
end X86
module
namespace EptCapability
namespace VmxMsr
namespace VmxSupport
namespace X86
open Insn Vmcs
public import X86.Msr.Masks
public import X86.Sem.Fault
public import X86.State.VmxControl
structure AllowedBits where
structure Default1Field where
that are. A.2. -/
variable (x : VmxSupport)
