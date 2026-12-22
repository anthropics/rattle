




































    [(0, r.interruptShadow == .sti), (1, r.interruptShadow == .movSs), (3, r.nmiBlocked)]
  (selector base limit rights : Bits 64)
  (v.get injectedEvent).splice 32 (Bits.zext 32 (v.get injectedErrorCode))
  Bits.ofFlags 64
  if v.has .shadowing && v.get linkPointer != everyBit then some (v.get linkPointer).toNat else none
  v.injects [.hardwareException] && v.injected.vector == vector
  | .cs => .cs
  | .ds => .ds
  | .es => .es
  | .fs => .fs
  | .gs => .gs
  | .ss => .ss
  ⟨v.get (guestSelector k), v.get (guestBase k), v.get (guestLimit k), v.get (guestRights k)⟩
-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-! Errors of VMX instructions. SDM 3C Table 33-1. -/
/-! Flags in the exit reason, above the basic reason in bits 15:0. SDM 3C Table 27-19. -/
/-! Qualifications of an entry that finds the guest's state invalid. -/
/-! The parts of VMCS fields. SDM 3C Tables 27-2 to 27-4 and 27-18, 29.8 and 30.7. -/
/-! Types of system segments, then of accessed data and code. -/
/-- A return from a handler does not unblock NMIs. SDM 3C 28.3. -/
/-- The four fields of a segment register. -/
@[expose] public section
def accessed : Bool := s.rights.bit 0
def ActivityState.all : List ActivityState := [.active, .halted, .shutdown, .waitForSipi]
def ActivityState.number (a : ActivityState) : Bits 64 := Bits.ofNat 64 (all.idxOf a)
def afterMovSs : Nat := 26
def alreadyOn : Nat := 15
def badInvalidation : Nat := 28
def big : Bool := s.rights.bit 14
def blockedByMovSs : Bool := (v.get interruptibility).bit 1
def blockedByNmi : Bool := (v.get interruptibility).bit 3
def blockedBySmi : Bool := (v.get interruptibility).bit 2
def blockedBySti : Bool := (v.get interruptibility).bit 0
def busLock : Nat := 11
def busLock : Nat := 26
def callInRoot : Nat := 1
def clearBadAddress : Nat := 2
def clearOwnRegion : Nat := 3
def cr0 : Cr0 := .ofBits (v.get guestCr0)
def cr4 : Cr4 := .ofBits (v.get guestCr4)
def cs : SegmentFields := v.segmentFields .cs
def dpl : Nat := s.rights.field 5 2
def enabled : Nat := 12
def entryFailed : Nat := 31
def flags : SystemFlags := .ofBits (v.get guestRflags)
def general : Nat := 0
def granular : Bool := s.rights.bit 15
def hits : Bits 64 := 0xF#64
def hostSelector (s : Seg) : Nat := hostEsSelector + 2 * s.number
def injected : EventWord :=
def injects (kinds : List EventKind) : Bool := v.injected.isOneOf kinds
def injectsException (vector : Bits 8) : Bool :=
def injectsMonitorTrap : Bool := v.injects [.other] && v.injected.vector == 0#8
def inState (a : ActivityState) : Bool := v.get activityState == a.number
def invalidControls : Nat := 7
def invalidHost : Nat := 8
def iretKeepsBlocking : Bool := v.has .nmiExiting && !v.has .virtualNmis
def isBusyTask16 : Bool := s.type == 3
def isBusyTask32 : Bool := s.type == 11
def isConformingCode : Bool := s.type == 13 || s.type == 15
def isLocal : Bool := s.selector.bit 2
def isLocalTable : Bool := s.type == 2
def isNonconformingCode : Bool := s.type == 9 || s.type == 11
def isSystem : Bool := !s.rights.bit 4
def isWritableData : Bool := s.type == 3
def isWritableDown : Bool := s.type == 7
def leavingLongMode : Bits 32 := 6#32
def leftEnclave : Bool := (v.get interruptibility).bit 4
def link : Nat := 4
def loadBadAddress : Nat := 9
def loadingMsrs : Bits 32 := 4#32
def loadOwnRegion : Nat := 10
def long : Bool := s.rights.bit 13
def nmiAfterSti : Nat := 3
def noSuchField : Nat := 12
def notClear : Nat := 4
def notLaunched : Nat := 5
def pdptes : Bits 32 := 2#32
def pdptes : Nat := 2
def pends (bit : Nat) : Bool := (v.get pendingDebug).bit bit
def present : Bool := s.rights.bit 7
def readable : Bool := !s.rights.bit 3 || s.rights.bit 1
def readOnlyField : Nat := 13
def Regs.interruptibility (r : Regs) : Bits 64 :=
def rpl : Nat := s.selector.field 0 2
def segmentFields (k : Slot) : SegmentFields :=
def shadowVmcs : Option PAddr :=
def singleStep : Nat := 14
def Slot.ofSeg : Seg → Slot
def ss : SegmentFields := v.segmentFields .ss
def storingMsrs : Bits 32 := 1#32
def taskSize : Size16To32 := if s.rights.bit 3 then .b32 else .b16
def transaction : Nat := 16
def type : Nat := s.rights.field 0 4
def usable : Bool := !s.rights.bit 16
def virtualTpr : PAddr := (v.get virtualApic).toNat + VirtualApic.tpr
def VmxGuest.persistGuest (g : VmxGuest) : Sem Unit := Virt.persistMode (.vmxGuest g)
def VmxGuest.setGuest (g : VmxGuest) : Sem Unit := Virt.setMode (.vmxGuest g)
def withResumeFlag (rflags : Bits 64) (rf : Bool) : Bits 64 := rflags.setBit 16 rf
def wrongRevision : Nat := 11
end EntryFailure
end ExitReason
end PendingDebug
end SegmentFields
end Vmcs
end VmxAbort
end VmxError
end X86
module
namespace EntryFailure
namespace ExitReason
namespace PendingDebug
namespace SegmentFields
namespace Vmcs
namespace VmxAbort
namespace VmxError
namespace X86
open Insn
public import X86.Virt.Rights
public import X86.Virt.VirtualApic
structure SegmentFields where
variable (s : SegmentFields)
variable (v : Vmcs)
