-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
module

public import X86.Insn.System.UintrInstr
public import X86.Virt.Vmx.Exit

/-! Virtual interrupts. Each operation returns the guest's new state. SDM 3C 32.1, 32.2, 32.4.3.2
and 32.6. -/

@[expose] public section
namespace X86
open Insn Sem Virt Vmcs VirtualApic

namespace VmxGuest
variable (g : VmxGuest)

/-- RVI and SVI: the highest virtual interrupts requested and in service. -/
def rvi : Bits 8 := (g.vmcs.get guestInterruptStatus).slice 0 8
def svi : Bits 8 := (g.vmcs.get guestInterruptStatus).slice 8 8

def withStatus (rvi svi : Bits 8) : VmxGuest :=
  { g with vmcs := g.vmcs.set guestInterruptStatus (Bits.zext 64 (svi ++ rvi)) }

/-- An exit is due after the instruction. -/
def owing (code info : Nat) : VmxGuest :=
  { g with trapExit := some (.qualified code (.ofNat 64 info)) }

/-- Besides TPR and PPR, the registers that software must leave alone while the guest runs.
SDM 3C 32.1.1. -/
def ownedRegisters : List Nat :=
  let sets := [isr, irr].flatMap fun first => (List.range 8).map (first + 16 * ·)
  (if g.delivers then eoi :: sets else []) ++
    if g.delivers || g.vmcs.has .ipiVirtualization then [icrLow, icrHigh] else []

def leaseApic : Sem Unit := do
  lease (g.apic + (← anyOf tpr g.ownedRegisters)) 4
  when g.delivers do
    if ← shows .virtualPprInPage then occupy (g.apic + ppr) 4 else lease (g.apic + ppr) 4

/-- The processor's own change to the page. -/
def changingApic (m : Sem VmxGuest) : Sem VmxGuest := do
  checkLeases
  release [g.apic]
  let next ← m
  g.leaseApic
  pure next

def highest (first : Nat) : Sem (Bits 8) := do return (← g.apic.vectors first).highest.getD 0#8

def virtualizePpr : Sem VmxGuest := do
  let task := Bits.zext 8 (← g.apic.read tpr)
  pure { g with priority := processorPriority task (priorityClass g.svi) }

def evaluate : VmxGuest :=
  let above := g.priority.field 4 4 <ᵇ g.rvi.field 4 4
  { g with recognized := above && !g.vmcs.has .interruptWindow }

def virtualizeTpr : Sem VmxGuest := do
  if g.delivers then do pure (← g.virtualizePpr).evaluate
  else if (← g.apic.read tpr).field 4 4 <ᵇ (g.vmcs.get tprThreshold).field 0 4 then
    pure (g.owing VmxExit.tprThreshold 0)
  else pure g

def endService : Sem VmxGuest := do
  g.apic.assignOwned isr g.svi false
  (g.withStatus g.rvi (← g.highest isr)).virtualizePpr

def virtualizeEoi : Sem VmxGuest := do
  let vector := g.svi.toNat
  let next ← g.endService
  if (g.vmcs.get (eoiExitBitmaps + 2 * (vector / 64))).bit (vector % 64) then
    pure (next.owing VmxExit.virtualizedEoi vector)
  else pure next.evaluate

def request (vector : Bits 8) : VmxGuest :=
  if Bits.ult g.rvi vector then g.withStatus vector g.svi else g
