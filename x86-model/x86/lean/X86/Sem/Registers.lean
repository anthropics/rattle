


















      offered.all fun x => Bits.ule x (priorityClass v)
      priorityMoved := false }
      subPriority := v.slice 0 4, priorityRaced := raced, priorityReset := false
    let inputs := (← startRegs).flags.toBits.toNat :: n :: operands.map Bits.toNat
    let offered := a.deliverable.map priorityClass
    let own := Flags.ofBits ((← cpu).result u 64 inputs)
    let raced := (a.raced || offered.any (Bits.ult old)) &&
    Sem Unit := do
    Sem.forM (fun flag => setFlag flag (own.get flag)) flags
    { a with
  if ← shows (.free u) then Sem.forM (fun flag => do setFlag flag (← anyBool)) flags else do
  let a ← ask .readApic
  let level := a.isr.highest.filter fun vector => a.tmr.bit vector.toNat
  let old := (← regs).cr8
  modifyRegs fun r => { r with cr8 := priorityClass v }
  modifyRegs fun r => { r with flags := .ofBits v, systemFlags := .ofBits v }
  modifyRegs fun r => { r with systemFlags := f r.systemFlags }
  when (!a.suppressEoiBroadcast) (Sem.forM (fun vector => askPlatform (.eoi vector)) level.toList)
  whenShown d (Sem.forM forgetUpperHalf [.rax, .rcx, .rdx, .rbx, .rsp, .rbp, .rsi, .rdi])
  writeApic Apic.eoi
  writeApic fun a =>
-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-! Reading and writing registers, flags and the interrupt controller. -/
/-- Give `flags` any values, or the processor's own function of the old flags, the width and the
/-- Write the task priority. The write races with an offered interrupt that it newly masks. -/
@[expose] public section
def forgetUpperHalf (g : Gpr) : Sem Unit := do setGpr g ((← gpr g).splice 32 (← anyBits 32))
def gpr (g : Gpr) : Sem (Bits 64) := do return (← regs).gpr.get g
def setFlag (flag : Flag) (b : Bool) : Sem Unit := setFlags fun f => f.set b flag
def setFlags (f : Flags → Flags) : Sem Unit := modifyRegs fun r => { r with flags := f r.flags }
def setGpr (g : Gpr) (v : Bits 64) : Sem Unit := modifyRegs fun r => { r with gpr := r.gpr.set g v }
def setMonitored (line : Loc) : Sem Unit := modifyRegs fun r => { r with monitored := line }
def setOnlyFlag (flag : Flag) (b : Bool) : Sem Unit := setFlags (Flags.only flag b)
def setRflags (v : Bits 64) : Sem Unit :=
def setSystemFlags (f : SystemFlags → SystemFlags) : Sem Unit :=
def setTpr (v : Bits 8) : Sem Unit := do
def setUintr (f : Uintr → Uintr) : Sem Unit := modifyRegs fun r => { r with uintr := f r.uintr }
def undefine (u : ChipResult) {n : Nat} (operands : List (Bits n)) (flags : List Flag) :
def usuallyKeepUpperHalves (d : Choice) : Sem Unit := do
def writeApic (f : Apic → Apic) : Sem Unit := ask (.writeApic f)
def writeEoi : Sem Unit := do
end X86.Sem
module
namespace X86.Sem
operands. -/
public import X86.Machine.ApicRules
public import X86.Sem.Sem
