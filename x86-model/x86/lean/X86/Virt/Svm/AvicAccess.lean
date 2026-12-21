-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
module

public import X86.Msr.Msr
public import X86.Virt.Svm.Avic
public import X86.Virt.Svm.AvicWindow

/-! A guest's accesses to its interrupt controller under AVIC. APM 2 Table 15-22 and 15.29.10. -/

@[expose] public section
namespace X86
open Insn Sem
namespace SvmGuest
open Virt Vmcb VirtualApic
variable (g : SvmGuest)

/-- `count` registers from `first` on. -/
def among (first count register : Nat) : Bool := first ≤ᵇ register && register <ᵇ first + 16 * count

def isExtendedLvt : Nat → Bool := among extendedLvt 8

/-- Extended LVT entries may fault even with the feature (AMD erratum 1458). Unused numbers
among the extended registers usually fault (against APM 2 15.29.8.1; from 580H, Table 15-22). -/
def faults (register : Nat) (writes : Bool) : Sem Bool := do
  if isExtendedLvt register then
    if (← cpu).has .avicExtendedLvt then anyBool else pure true
  else if among (extended + 0x30) 5 register || extendedLvt <ᵇ register then do
    pure (!(← shows .avicFree))
  else pure ([apr, currentCount].contains register || extended ≤ᵇ register ||
    (writes && ([version, ppr].contains register || among isr 24 register)))

def traps (register : Nat) : Bool :=
  [apicId, esr, divider].contains register || among remoteRead 4 register ||
    among timer 7 register || isExtendedLvt register

def exitIfFaults (register : Nat) (writes : Bool) : Sem Unit := do
  when (← faults register writes) do
    vmExit (.svm ⟨SvmExit.noAcceleration, some (accessInfo register writes), none,
      ← avicNextRip, []⟩)

/-- The busy bit and reserved bits usually stay as written. -/
def tidyIcr : Sem Unit := whenShown .avicFree do
  let x := (← g.apic.read icrLow).zext 64
  let kept ← disturb (x &&& ~~~ApicMsr.icrBits.setBit 12 false) x
  g.apic.write icrLow (kept.zext 32)

/-- What follows a write that has reached the page. -/
def afterWrite (register : Nat) : Sem Unit := do
  if register == tpr then do g.writeTpr ((← g.apic.read tpr).field 4 4)
  else if register == eoi then g.writeEoi
  else if register == icrLow then do
    g.tidyIcr
    g.send ((← g.apic.read icrHigh) ++ (← g.apic.read icrLow))
  else when (traps register) (g.trap SvmExit.noAcceleration (accessInfo register true) none)

/-- Other accesses are undefined (APM 2 16.3.2). An exchange is usually refused as a write. Whether
it counts as a bus lock is not modelled. -/
def admit (x : ApicUse) : Sem Unit := do
  stuckUnless (x.offset % 16 == 0 && x.size == 4)
  when x.locks do
    stuckIf (g.vmcb.intercepts SvmExit.busLock || (← detectsBusLocks))
  whenShownIf .avicFree x.locks (exitIfFaults x.offset false)
  exitIfFaults x.offset x.writes
