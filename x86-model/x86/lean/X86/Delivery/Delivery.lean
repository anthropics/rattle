-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
module

public import X86.Delivery.FredDelivery
public import X86.Delivery.LegacyDelivery
public import X86.Delivery.LongDelivery
public import X86.Sem.Progress

/-! Delivering an interrupt is a forced call: look the vector up in the interrupt descriptor table
(IDT), switch to the handler's privilege level and stack, save where to return to, and jump.
Delivery reads and writes memory, so it can itself fault. SDM 3A 7.14 and 2A INT n, APM 2 8.9. -/

@[expose] public section
namespace X86
open Sem
namespace Delivery

def enterByMode (e : Interrupt) : Sem Unit := do
  match (← regs).mode with
  | .real16 | .real32 => enterReal e
  | .v86 | .wideV86 | .protected16 | .protected32 => enterProtected e
  | _ => do if (← regs).cr4.fred then Fred.enter e else enterLong e

/-- The manuals differ on whether an alignment fault is marked external, and on what it does
during a double fault, so that case may be stuck. SDM 3A 7.15 (vectors 8, 17), APM 2 8.2.9 and
8.2.17. -/
def raiseDuring (e : Interrupt) : Exception → Sem Unit
  | .alignmentCheck _ => do
    when e.isDoubleFault (maybe (stuck .system))
    raise (.alignmentCheck (e.setsExt && (← anyBool)))
  | fault => raise fault

def isDebug : Interrupt → Bool
  | .exception (.debug _) => true
  | _ => false

/-- A debug handler also receives the trap that a load of SS held back. -/
def enter (e : Interrupt) : Sem Unit := do
  notifyHost (.delivering e (← regs).rip)
  onFault (enterByMode e) (raiseDuring e)
  when (isDebug e) (modifyRegs (setDue .no))
  notifyHost .delivered

/-- Whether a page fault shows any value in place of AMD's tag, as it may for an access that ran
into the tag's bits. APM 2 5.10.3. -/
def losesTag (address : Bits 64) : Sem Bool := do
  let r ← regs
  pure ((← showsIf .faultTagFree r.efer.uaie) || (r.efer.uaie && Segmentation.tagged r address))

