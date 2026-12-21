-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
module

public import X86.Insn.System.Privileged
public import X86.Insn.System.VirtualMachine
public import X86.Virt.Svm.Avic
public import X86.Virt.Svm.Check
public import X86.Virt.Svm.Exit

/-! The SVM instructions. APM 2 15.5 and 15.17. -/

@[expose] public section
namespace X86
open Insn Sem Virt

/-- A startup signal that came while INIT was held back may be lost. -/
def setGif : Sem Unit := do
  when (!(← regs).virt.gif) (maybe (writeApic fun a =>
    if a.initPending then { a with sipiVector := none } else a))
  setVirt fun v => { v with gif := true }

namespace Vmcb

def address (size : Size16Up) : Sem PAddr := do
  let a ← implicitAddress size
  gpIf (!(← cpu).aligned 12 a)
  pure a.toNat

/-- The parts of a page, as offset and size, that VMRUN may use: all but the fields of VMSAVE. -/
def vmrunParts : List (Nat × Nat) :=
  [(0, Save.fs), (Save.gdtr, 16), (Save.idtr, 16), (Save.tr + 16, Save.star - (Save.tr + 16)),
   (Save.cr2, pageBytes - Save.cr2)]

/-- One part is leased. Some run picks the part that software goes on to change. -/
def leaseBlock (a : PAddr) : Sem Unit := do
  let x ← anyOf (0, hostArea) ((Save.es, Save.fs - Save.es) :: vmrunParts.drop 1)
  lease (a + x.1) x.2

/-- The area stays the processor's until its address is written again, as it may skip saving
what has not changed. -/
def saveHost (area : PAddr) : Sem Unit := do
  checkLeases
  when (← regs).virt.leases.isEmpty do
    if ← shows .wholeSaveArea then occupy area pageBytes
    else Sem.forM (fun x => occupy (area + x.1) x.2) vmrunParts

/-- An exit writes these even if the guest has not changed them. -/
def alwaysWritten : List Nat :=
  [attrib Save.cs, Save.cpl, Save.rflags, Save.rip, Save.rsp, Save.ssp, Save.isstAddr,
   Save.debugCtl, Save.specCtrl] ++ branchFields

def adjustments (raw : Vmcb) (loaded : List Slot) : List (Nat × Bits 64) :=
  (loaded.filter fun x => raw.fill [x] != raw && !alwaysWritten.contains x.offset).map
    fun x => (x.offset, x.value)

/-- Compares with the last exit of a guest with this ASID, if it ran. -/
def checkFlushed (v : Vmcb) (cached : List (PAddr × Vmcb)) : Sem Unit := do
  let last := cached.find? fun x => x.2.guestAsid == v.guestAsid
  let ran := last.filter fun x => (x.2.word exitCode).toNat != SvmExit.invalid
  let needs := fun d => do misusedIf (← showsIf d (← ask (.virt (.caches v.guestAsid))))
  let wp := fun (x : Vmcb) => (Cr0.ofBits (x.word Save.cr0)).wp
  when (!ran.any fun x => v.samePaging x.2) (needs .controlsNeedFlush)
  when (ran.any fun x => wp v != wp x.2) (needs .writeProtectNeedsFlush)

/-- With xAVIC, the page of any sibling that ran here since a flush may still be reached.
APM 2 15.29.4.3 names only the last one. -/
def checkSiblings (v : Vmcb) : Sem Unit := do
  let own : AvicPages := ⟨v.frame physicalTable, v.frame nestedCr3, (v.word backingPage).toNat⟩
  let others := (← regs).virt.entered.filter fun x =>
    x != own && v.tlbCommand != 1 && (v.tlbCommand != 3 || !x.sameGuest own)
  let stale := others.any fun x => x.sameGuest own && x.backing != own.backing
  misusedIf (← showsIf .apicPageIgnoresAsid (v.xAvic && stale))
  setVirt fun s => { s with entered := own :: others }

/-- What VMRUN delivers itself runs in the host's interrupt shadow, the guest's or none. -/
def leakInterruptShadow : Sem Unit := do
  let host := if (← startRegs).interruptShadow == .none then InterruptShadow.none else .sti
  let shadow ← if ← shows .hostShadowEnds then do
    anyOf .none [(← regs).interruptShadow] else pure host
  modifyRegs fun r => { r with interruptShadow := shadow }

/-- The guest's shadow acts as after STI or MOV SS. -/
def startGuest : Sem Unit := do
  trimStack
  when ((← regs).interruptShadow == .sti) do
    whenShown .guestInterruptShadowHoldsTraps
      (modifyRegs fun r => { r with interruptShadow := .movSs })

