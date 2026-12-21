-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
module

public import X86.State.GuestSpace
public import X86.State.SvmExit
public import X86.State.SvmState
public import X86.State.VmxState

/-! A host runs a guest under a control structure in memory: Intel's VMCS or AMD's VMCB. It holds
the guest's registers and lists the events that return to the host, which are called exits.
SDM 3C 26 and 27, APM 2 15.5. -/

@[expose] public section
namespace X86

inductive VirtMode
  /-- Neither a guest nor in VMX operation. An AMD host is bare. -/
  | bare
  | vmxRoot (x : VmxRoot)
  | vmxGuest (g : VmxGuest)
  /-- A failed exit stops the processor until a reset. SDM 3C 30.7. -/
  | vmxAborted
  | svmGuest (g : SvmGuest)

/-- Memory within one page that software must leave alone for now: an active VMCS, the VMXON
region, AMD's host save area, or a VMCB, bitmap, list, log or virtual APIC register in use. -/
structure Lease where
  start : PAddr
  size : Nat
  /-- The processor may write anything there. -/
  occupied : Bool
  /-- Some of the bytes, as the processor last saw them. -/
  seen : Bytes

def Lease.admits (x : Lease) (a : PAddr) : Bool :=
  x.occupied && x.start ≤ᵇ a && a <ᵇ x.start + x.size

def Lease.afterWrite (x : Lease) (y : ByteUpdate) : Lease :=
  if x.admits y.addr then { x with seen := [(y.addr, y.new)] } else x

def Lease.brokenBy (x : Lease) (bytes : Bytes) : Bool := x.seen.loc == bytes.loc && x.seen != bytes

/-- What a host adds to the FRED frame of an event that it injects. SDM 3C 29.6.1. -/
structure InjectedData where
  data : Bits 64
  nestedException : Bool

structure Virt where
  mode : VirtMode
  /-- AMD's global interrupt flag. -/
  gif : Bool
