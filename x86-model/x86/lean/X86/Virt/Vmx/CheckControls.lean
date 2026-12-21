-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
module

public import X86.Virt.Vmx.Check

/-! Checks on the controls. SDM 3C 29.2.1. -/

@[expose] public section
namespace X86
open Insn Sem Virt

namespace Vmcs
variable (v : Vmcs) (c : CpuModel)

def settingsAllowed : Bool :=
  c.vmx.controls.all fun x => !v.counts x.1 || x.2.admits everyBit (v.get x.1)

def pages : List (VmxControl × List Nat) :=
  [(.ioBitmaps, [ioBitmapA, ioBitmapB]), (.useMsrBitmaps, [msrBitmaps]),
   (.tprShadow, [virtualApic]), (.apicAccesses, [apicAccess]), (.pml, [pmlAddress]),
   (.subPageWrites, [subPageTable]), (.eptpSwitching, [eptpList]),
   (.shadowing, [vmreadBitmap, vmwriteBitmap]), (.eptViolationVe, [veInformation]),
   (.pasidTranslation, [lowPasidDirectory, highPasidDirectory])]

/-- Any control on the left needs all those on the right. -/
def needed : List (List VmxControl × List VmxControl) :=
  [([.virtualNmis], [.nmiExiting]), ([.nmiWindow], [.virtualNmis]),
   ([.x2apicMode, .apicRegisters, .interruptDelivery, .ipiVirtualization], [.tprShadow]),
   ([.interruptDelivery], [.interruptExiting]),
   ([.postedInterrupts], [.interruptDelivery, .acknowledge]),
   ([.pml, .unrestricted, .modeBasedExecute, .subPageWrites, .tracePhysical, .pebsPhysical, .hlat,
     .pagingWrite, .pagingVerification, .eptpSwitching], [.ept]),
   ([.tracePhysical], [.loadRtitCtl, .clearRtitCtl]), ([.apicTimer], [.interruptDelivery]),
   ([.saveTimer], [.preemption])]

/-- The address is aligned, and so many bytes further on is still an address. -/
def reaches (zeros field bytes : Nat) : Bool :=
  c.aligned zeros (v.get field) && (v.get field).toNat + bytes <ᵇ 2 ^ c.physBits

def msrLists : List (Nat × Nat) :=
  [(exitMsrStore, exitMsrStoreCount), (exitMsrLoad, exitMsrLoadCount),
   (entryMsrLoad, entryMsrLoadCount)]

def msrListRules : EntryRules :=
  msrLists.map fun x =>
    (v.get x.2 != 0#64, [v.reaches c 4 x.1 (16 * (v.get x.2).toNat - 1)])
