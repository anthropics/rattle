

















    pastUnknown := false, saveAreaUnknown := false, injected := none, branches := []
    pastUnknown := v.pastUnknown, saveAreaUnknown := v.saveAreaUnknown }
    space := .blank }
    vmcbCache := if v.inGuest then [] else v.vmcbCache, entered := v.entered
  (pastUnknown saveAreaUnknown : Bool)
  /-- A failed exit stops the processor until a reset. SDM 3C 30.7. -/
  /-- AMD's global interrupt flag. -/
  /-- AMD's records of the last branch and the one before an interrupt, as far as known. -/
  /-- Each VMCB as its last exit under each ASID left it, latest first. INIT on the host keeps
  /-- Neither a guest nor in VMX operation. An AMD host is bare. -/
  /-- Some of the bytes, as the processor last saw them. -/
  /-- The address space, in a guest. -/
  /-- The processor may write anything there. -/
  /-- The processor tried to enter a guest before the run began. An entry under EPT, or any on AMD,
  /-- The virtual processors entered since their guest was last flushed. INIT keeps them. -/
  branches : List (Bits 64)
  data : Bits 64
  entered : List AvicPages
  gif : Bool
  if x.admits y.addr then { x with seen := [(y.addr, y.new)] } else x
  injected : Option InjectedData
  is stuck until it has flushed all that it cached from second tables and, on AMD, has been told
  leases : List Lease
  match v.mode with
  match v.mode with
  match v.mode with
  match v.mode with
  mode : VirtMode
  nestedException : Bool
  occupied : Bool
  seen : Bytes
  size : Nat
  space : GuestSpace
  start : PAddr
  the address of the save area again. INIT keeps these. -/
  them. APM 2 15.15. -/
  vmcbCache : List (PAddr × Vmcb)
  x.occupied && x.start ≤ᵇ a && a <ᵇ x.start + x.size
  { mode := .bare, gif := true, leases := [], vmcbCache := [], entered := []
  { Virt.initial with
  | .bare => true
  | .svmGuest _ => true
  | .vmxGuest _ => true
  | .vmxGuest _ | .svmGuest _ => true
  | _ => false
  | _ => false
  | _ => false
  | _ => false
  | bare
  | svm (x : SvmExit)
  | svmGuest (g : SvmGuest)
  | vmx (x : VmxExit)
  | vmxAborted
  | vmxGuest (g : VmxGuest)
  | vmxRoot (x : VmxRoot)
-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-! A host runs a guest under a control structure in memory: Intel's VMCS or AMD's VMCB. It holds
/-- Memory within one page that software must leave alone for now: an active VMCS, the VMXON
/-- What a host adds to the FRED frame of an event that it injects. SDM 3C 29.6.1. -/
@[expose] public section
def Lease.admits (x : Lease) (a : PAddr) : Bool :=
def Lease.afterWrite (x : Lease) (y : ByteUpdate) : Lease :=
def Lease.brokenBy (x : Lease) (bytes : Bytes) : Bool := x.seen.loc == bytes.loc && x.seen != bytes
def Virt.afterInit (v : Virt) : Virt :=
def Virt.inGuest (v : Virt) : Bool :=
def Virt.initial : Virt :=
def Virt.inSvmGuest (v : Virt) : Bool :=
def Virt.inVmxGuest (v : Virt) : Bool :=
def Virt.isBare (v : Virt) : Bool :=
end X86
inductive VirtMode
inductive VmExit
module
namespace X86
public import X86.State.GuestSpace
public import X86.State.SvmExit
public import X86.State.SvmState
public import X86.State.VmxState
region, AMD's host save area, or a VMCB, bitmap, list, log or virtual APIC register in use. -/
SDM 3C 26 and 27, APM 2 15.5. -/
structure InjectedData where
structure Lease where
structure Virt where
the guest's registers and lists the events that return to the host, which are called exits.
