


























      post (entry.toNat - 1) vector.toNat
      pure g
      when waits (fence .drain)
    fun (x : Bits 64) => x.setBit (vector % 64) true)
    g.apic.write (irr + 16 * k) ((← g.apic.read (irr + 16 * k)) ||| x)
    g.apic.write eoi 0#32
    g.keepBits icrHigh 0xFF000000#32
    g.keepBits tpr 0xFF#32
    g.sendToOther true low ((← g.apic.read icrHigh).field 24 8)
    g.virtualizeEoi
    g.virtualizeIpi waits (low.slice 0 8) target
    g.virtualizeSelfIpi (low.slice 0 8)
    g.virtualizeTpr
    if !(← cpu).aligned 6 (entry ^^^ 1#64) then pure refused else do
    if g.delivers || g.vmcs.has .ipiVirtualization then [icrLow, icrHigh] else []
    if ← shows .virtualPprInPage then occupy (g.apic + ppr) 4 else lease (g.apic + ppr) 4
    let entry ← loadPhysical 64 ((g.vmcs.get pidPointerTable).toNat + 8 * target)
    let x ← updatePhysical (descriptor + 4 * k) fun _ => 0#32
    misusedIf (entry.bit 0 && entry.field 1 5 != 0)
    pure (Bits.zext 256 x <<< (32 * k)))
    pure (g.owing VmxExit.tprThreshold 0)
    pure (next.owing VmxExit.virtualizedEoi vector)
    pure g
    recognized := false, priority := priorityClass g.rvi ++ 0#4 }
    when (g.vmcs.has .ipiVirtualization) (g.apic.awaitWrite icrLow)
  (g.withStatus g.rvi (← g.highest isr)).virtualizePpr
  (if g.delivers then eoi :: sets else []) ++
  checkLeases
  else do
  else if (← g.apic.read tpr).field 4 4 <ᵇ (g.vmcs.get tprThreshold).field 0 4 then
  else if offset / 4 == icrHigh / 4 then do
  else if offset == eoi && g.delivers then do
  else if offset == icrLow then g.sendIcr
  else pure (g.owing VmxExit.apicWrite icrLow)
  else pure (g.owing VmxExit.apicWrite offset)
  else pure g
  else pure next.evaluate
  g.apic.assignOwned irr vector true
  g.apic.assignOwned isr g.svi false
  g.apic.write register ((← g.apic.read register) &&& bits)
  g.leaseApic
  if !legalVector vector || (g.vmcs.get lastPidPointer).toNat <ᵇ target then pure refused else do
  if (g.vmcs.get (eoiExitBitmaps + 2 * (vector / 64))).bit (vector % 64) then
  if Bits.ult g.rvi vector then g.withStatus vector g.svi else g
  if g.delivers && low &&& ~~~0x48FF#32 == 0x40000#32 && low.field 4 4 != 0 then
  if g.delivers then do pure (← g.virtualizePpr).evaluate
  if g.vmcs.has .ipiVirtualization && low &&& ~~~0x40FF#32 == 0#32 then
  if offset == tpr then do
  lease (g.apic + (← anyOf tpr g.ownedRegisters)) 4
  let above := g.priority.field 4 4 <ᵇ g.rvi.field 4 4
  let descriptor := (g.vmcs.get postedDescriptor).toNat
  let idle := fun (x : Bits 64) => Upid.wantsNotification (Bits.zext 128 x)
  let low ← g.apic.read icrLow
  let next ← g.endService
  let next ← m
  let old ← updatePhysical (descriptor + 32) fun x => x ||| Bits.ofBool 64 (idle x)
  let refused := g.owing VmxExit.apicWrite icrLow
  let sets := [isr, irr].flatMap fun first => (List.range 8).map (first + 16 * ·)
  let task := Bits.zext 8 (← g.apic.read tpr)
  let vector := g.svi.toNat
  let words ← parAll ((List.range 8).map fun k => do
  pure (g.request ((VectorSet.highest (words.foldl (· ||| ·) 0#256)).getD 0#8)).evaluate
  pure (g.request vector).evaluate
  pure next
  pure { g with priority := processorPriority task (priorityClass g.svi) }
  pure { g.withStatus (← g.highest irr) g.rvi with
  release [g.apic]
  void (par (g.apic.assignOwned irr g.rvi false) (g.apic.assignOwned isr g.rvi true))
  void (updatePhysical (descriptor + 32) fun (x : Bits 64) => x.setBit 0 false)
  void (updatePhysical (descriptor + 8 * (vector / 64))
  when (idle old) (Upid.notify (Bits.zext 128 old))
  when g.delivers do
  writeEoi
  { g with recognized := above && !g.vmcs.has .interruptWindow }
  { g with trapExit := some (.qualified code (.ofNat 64 info)) }
  { g with vmcs := g.vmcs.set guestInterruptStatus (Bits.zext 64 (svi ++ rvi)) }
-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-! Virtual interrupts. Each operation returns the guest's new state. SDM 3C 32.1, 32.2, 32.4.3.2
/-- A valid entry that sets any of bits 1 to 5 is not modelled: SDM 3C 32.1.6.2 gives an exit, but
/-- After its 256 requests, a descriptor is laid out like that for user interrupts. -/
/-- An exit is due after the instruction. -/
/-- Besides TPR and PPR, the registers that software must leave alone while the guest runs.
/-- Like a write to the real register, a command to others comes after older stores. The table may
/-- Only a fixed, edge-triggered command with a physical destination is sent on. -/
/-- Requests are taken in groups of 32. -/
/-- RVI and SVI: the highest virtual interrupts requested and in service. -/
/-- The effect of a write through the APIC-access page. -/
/-- The processor's own change to the page. -/
/-- The request may be cleared first, though SDM 3C 32.2.2 has it last. -/
@[expose] public section
and 32.6. -/
be read before non-temporal ones. -/
chips need not. The request `waits` for older stores or not. -/
def changingApic (m : Sem VmxGuest) : Sem VmxGuest := do
def emulateWrite (offset : Nat) : Sem VmxGuest := do
def endService : Sem VmxGuest := do
def evaluate : VmxGuest :=
def highest (first : Nat) : Sem (Bits 8) := do return (← g.apic.vectors first).highest.getD 0#8
def keepBits (register : Nat) (bits : Bits 32) : Sem Unit := do
def leaseApic : Sem Unit := do
def owing (code info : Nat) : VmxGuest :=
def ownedRegisters : List Nat :=
def post (descriptor : PAddr) (vector : Nat) : Sem Unit := do
def request (vector : Bits 8) : VmxGuest :=
def rvi : Bits 8 := (g.vmcs.get guestInterruptStatus).slice 0 8
def sendIcr : Sem VmxGuest := do
def sendToOther (waits : Bool) (low : Bits 32) (target : Nat) : Sem VmxGuest :=
def svi : Bits 8 := (g.vmcs.get guestInterruptStatus).slice 8 8
def takePosted : Sem VmxGuest := do
def takeRequested : Sem VmxGuest := do
def virtualizeEoi : Sem VmxGuest := do
def virtualizeIpi (waits : Bool) (vector : Bits 8) (target : Nat) : Sem VmxGuest := do
def virtualizePpr : Sem VmxGuest := do
def virtualizeSelfIpi (vector : Bits 8) : Sem VmxGuest := do
def virtualizeTpr : Sem VmxGuest := do
def withStatus (rvi svi : Bits 8) : VmxGuest :=
end VmxGuest
end X86
module
namespace VmxGuest
namespace X86
open Insn Sem Virt Vmcs VirtualApic
public import X86.Insn.System.UintrInstr
public import X86.Virt.Vmx.Exit
SDM 3C 32.1.1. -/
variable (g : VmxGuest)
