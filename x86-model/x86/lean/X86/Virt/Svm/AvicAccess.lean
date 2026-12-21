

















      ← avicNextRip, []⟩)
    (register == icrLow && [.lowest, .reserved, .extInt].contains (DeliveryMode.of v))))
    (uses.filter fun x => x.writes && ([tpr, eoi, icrLow].contains x.offset || traps x.offset))
    (writes && ([version, ppr].contains register || among isr 24 register)))
    among timer 7 register || isExtendedLvt register
    ApicMsr.keptOf v doubtful
    asMeasured (!legalVector (kept.slice 0 8))
    g.afterWrite register
    g.afterWrite x.offset
    g.send ((← g.apic.read icrHigh) ++ (← g.apic.read icrLow))
    g.send (Icr.toSelf kept)
    g.tidyIcr
    gpIf (!Bits.subsetOf v bits)
    if (← cpu).has .avicExtendedLvt then anyBool else pure true
    if register == eoi then maybe write else write
    if waits then fence .drain else g.apic.awaitWrite x.offset
    let waits ← anyBool
    let write := g.apic.write register (kept.slice 0 32)
    maybe gp
    pure (!(← shows .avicFree))
    pure v
    pure v
    stuckIf (g.vmcb.intercepts SvmExit.busLock || (← detectsBusLocks))
    unlessShown .avicFree gp
    vmExit (.svm ⟨SvmExit.noAcceleration, some (accessInfo register writes), none,
    when (!waits) (fence .drain))
    when (register == icrLow) (g.apic.write icrHigh (kept.slice 32 32))
    whenShown .avicFree (g.apic.write selfIpi (kept.slice 0 32))
  (Msr.ofIndex index).checkPresent
  [apicId, esr, divider].contains register || among remoteRead 4 register ||
  else do
  else if among (extended + 0x30) 5 register || extendedLvt <ᵇ register then do
  else if register == eoi then g.writeEoi
  else if register == icrLow then do
  else pure ([apr, currentCount].contains register || extended ≤ᵇ register ||
  else when (traps register) (g.trap SvmExit.noAcceleration (accessInfo register true) none)
  exitIfFaults register false
  exitIfFaults register true
  exitIfFaults x.offset x.writes
  g.apic.write icrLow (kept.zext 32)
  gpIf (register == selfIpi)
  gpIf (← showsIf .avicFree ((register == svr && ApicMsr.suppressesEoi v) ||
  if isExtendedLvt register then
  if register == selfIpi then do
  if register == tpr then do g.writeTpr ((← g.apic.read tpr).field 4 4)
  let c ← cpu
  let high ← if register == icrLow then g.apic.read icrHigh else pure 0#32
  let kept ← checkedValue index v
  let kept ← disturb (x &&& ~~~ApicMsr.icrBits.setBit 12 false) x
  let masks := fun (reg : ApicMsr) => (reg.writable c, reg.doubtful c)
  let register ← msrRegister index
  let register ← msrRegister index
  let uses ← throughApicPage g.apic g.admit m
  let x := (← g.apic.read icrLow).zext 64
  match (ApicMsr.ofIndex index).map masks with
  mayGpIf (register == timer && v.field 8 5 != 0)
  pure (high ++ (← g.apic.read register))
  pure (ofMsr index)
  Sem.forM (fun x => do
  stuckUnless (x.offset % 16 == 0 && x.size == 4)
  stuckUnless (← ask .readApic).x2Mode
  unlessShown .apicWriteKeepsBuffer (fence .drain)
  when (register == eoi) (unlessShown .avicFree gp)
  when (← faults register writes) do
  when x.locks do
  whenShownIf .avicFree x.locks (exitIfFaults x.offset false)
  | none => do
  | some (none, _) => do
  | some (some bits, doubtful) => do
-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-! A guest's accesses to its interrupt controller under AVIC. APM 2 Table 15-22 and 15.29.10. -/
/-- `count` registers from `first` on. -/
/-- A write that has no other effect is a plain store. Others act once they have reached the page,
/-- A write to a read-only register may exit as the table says. -/
/-- EOI need not reach the page. -/
/-- Extended LVT entries may fault even with the feature (AMD erratum 1458). Unused numbers
/-- Other accesses are undefined (APM 2 16.3.2). An exchange is usually refused as a write. Whether
/-- The busy bit and reserved bits usually stay as written. -/
/-- The checks of x2APIC mode come first. The host must be in that mode. -/
/-- What follows a write that has reached the page. -/
@[expose] public section
among the extended registers usually fault (against APM 2 15.29.8.1; from 580H, Table 15-22). -/
def admit (x : ApicUse) : Sem Unit := do
def afterWrite (register : Nat) : Sem Unit := do
def among (first count register : Nat) : Bool := first ≤ᵇ register && register <ᵇ first + 16 * count
def checkedValue (index : Bits 32) (v : Bits 64) : Sem (Bits 64) := do
def exitIfFaults (register : Nat) (writes : Bool) : Sem Unit := do
def faults (register : Nat) (writes : Bool) : Sem Bool := do
def isExtendedLvt : Nat → Bool := among extendedLvt 8
def isVirtualMsr (index : Bits 32) : Bool := g.vmcb.flag x2AvicEnable && ApicMsr.inRange index
def msrRegister (index : Bits 32) : Sem Nat := do
def readApicMsr (index : Bits 32) : Sem (Bits 64) := do
def throughAvic (m : Sem Unit) : Sem Unit := do
def tidyIcr : Sem Unit := whenShown .avicFree do
def traps (register : Nat) : Bool :=
def writeApicMsr (index : Bits 32) (v : Bits 64) : Sem Unit := do
end SvmGuest
end X86
it counts as a bus lock is not modelled. -/
module
namespace SvmGuest
namespace X86
open Insn Sem
open Virt Vmcb VirtualApic
public import X86.Msr.Msr
public import X86.Virt.Svm.Avic
public import X86.Virt.Svm.AvicWindow
variable (g : SvmGuest)
which may be before older non-temporal stores. -/
