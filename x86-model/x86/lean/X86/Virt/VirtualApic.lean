

















    fun (x : Bits 32) => x.setBit (vector.field 0 5) on)
  (offset size : Nat)
  (reads writes locks : Bool)
  let register := first + 16 * vector.field 5 3
  let words ← parAll ((List.range 8).map fun k => p.read (first + 16 * k))
  p.write register ((← p.read register).setBit (vector.field 0 5) on)
  pure (words.zipIdx.foldl (fun x w => x.splice (32 * w.2) w.1) 0#256)
  void (updatePhysical (p + first + 16 * vector.field 5 3)
  void (updatePhysical (p + register) fun (v : Bits 32) => v)
-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-! A guest's interrupt controller as a page of memory that the processor keeps up to date.
/-- An access to the page, by offset and size. -/
/-- Change one member of a set atomically. -/
/-- Stands for the controller's page, above all memory. -/
/-- The address of the page. Registers have 32 bits and lie 16 bytes apart. -/
/-- The register behind an MSR of x2APIC mode. -/
/-- The same by a load and a store, for registers that the processor owns. -/
/-- The set held in eight registers. -/
/-- Wait for a write to reach the page, by an update that changes nothing. -/
@[expose] public section
abbrev VirtualApic := PAddr
def apicId : Nat := 0x20
def apicWindow : PAddr := 2 ^ 64
def apr : Nat := 0x90
def assign (first : Nat) (vector : Bits 8) (on : Bool) : Sem Unit :=
def assignOwned (first : Nat) (vector : Bits 8) (on : Bool) : Sem Unit := do
def awaitWrite (register : Nat) : Sem Unit :=
def currentCount : Nat := 0x390
def dfr : Nat := 0xE0
def divider : Nat := 0x3E0
def eoi : Nat := 0xB0
def esr : Nat := 0x280
def extended : Nat := 0x400
def extendedLvt : Nat := 0x500
def icrHigh : Nat := 0x310
def icrLow : Nat := 0x300
def irr : Nat := 0x200
def isr : Nat := 0x100
def ldr : Nat := 0xD0
def ofMsr (index : Bits 32) : Nat := 16 * index.field 0 8
def ppr : Nat := 0xA0
def read (register : Nat) : Sem (Bits 32) := loadPhysical 32 (p + register)
def remoteRead : Nat := 0xC0
def selfIpi : Nat := 0x3F0
def svr : Nat := 0xF0
def timer : Nat := 0x320
def tmr : Nat := 0x180
def tpr : Nat := 0x80
def vectors (first : Nat) : Sem VectorSet := do
def version : Nat := 0x30
def write (register : Nat) (v : Bits 32) : Sem Unit := storePhysical (p + register) v
end Virt
end VirtualApic
end X86
module
namespace Virt
namespace VirtualApic
namespace X86
open Sem
open Virt
public import X86.Virt.ControlMemory
SDM 3C 32, APM 2 15.29. -/
structure ApicUse where
variable (p : VirtualApic)
