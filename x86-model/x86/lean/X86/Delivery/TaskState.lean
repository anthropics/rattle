-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
module

public import X86.Sem.PageRoot
public import X86.Delivery.Tss

/-! The registers that a task switch saves in one task-state segment and loads from another.
SDM 3A 10.2.1 and 10.3, APM 2 12.2.4 and 12.3.2. -/

@[expose] public section
namespace X86
open Sem

inductive TaskField
  | root | ip | flags | localTable
  | general (g : Gpr)
  | selector (seg : Seg)
  deriving DecidableEq

namespace Tss

def fieldsAfterRoot (segments : List Seg) : List TaskField :=
  [.ip, .flags] ++ (List.range 8).map (fun i => .general (.ofNumber i))
    ++ segments.map .selector ++ [.localTable]

/-- The registers in slot order. -/
def fields (t : Tss) : List TaskField :=
  match t.size with
  | .b16 => fieldsAfterRoot [.es, .cs, .ss, .ds]
  | .b32 => .root :: fieldsAfterRoot Seg.all

/-- The registers follow the link and the three stacks. -/
abbrev firstField : Nat := 7

def slots (t : Tss) : List (Nat × TaskField) :=
  (List.range' firstField t.fields.length).zip t.fields

def slotOf (t : Tss) (f : TaskField) : Nat := firstField + (t.fields.takeWhile (· != f)).length

def afterFields (t : Tss) : Nat := firstField + t.fields.length

/-- All the slots may be checked for writing. A 32-bit task has one more, with the trap bit. -/
def probe (t : Tss) : Sem Unit :=
  let count := if t.size == .b16 then t.afterFields else t.afterFields + 1
  maybe (void (t.locate 0 (count * t.bits) .write))

/-- An effect of a task switch that a manual allows and not every chip has. -/
def whenEffectsFree (m : Sem Unit) : Sem Unit := do when (← showsBare .taskEffectsFree) m

/-- CR3 and the local table are saved by APM 2 12.3.1 but not by APM 2 12.2.4. -/
def save (t : Tss) (slot : Nat) : TaskField → Sem Unit
  | .root => do whenEffectsFree (t.write slot (← regs).cr3.toBits)
  | .ip => do t.write slot (← regs).rip
  | .flags => do t.write slot (← regs).rflags
  | .localTable => do whenEffectsFree (t.writeSelector slot (← regs).ldtr.selector)
  | .general g => do t.write slot (← gpr g)
  | .selector seg => do t.writeSelector slot ((← regs).segment seg).selector

/-- Unused bits may fault as in a move to CR3. Reserved bits in the top entries of PAE paging are
not modelled. -/
def setRoot (v : Bits 64) : Sem Unit := do
  let used := v.splice 0 (v.slice 0 12 &&& usedRootBits (← regs).paging)
  when (used != v && (← quirk .unusedControlBitsLoose)) (whenEffectsFree gp)
  let kept := if ← showsBare .taskEffectsFree then used else v
  persist fun r => { r with cr3 := .ofBits kept }
  let top ← pdptes (← regs).paging
  stuckUnless (← badPdptes (← regs).paging top).isEmpty
  keepPdptes top
  dropPdptes
  ask (.changeTlb (.invpcidContext 0#12))

/-- Takes effect at once. The SDM skips the load if paging is off or nothing changes. -/
def loadRoot (v : Bits 64) : Sem (Regs → Regs) := scratch do
  let r ← regs
  if !r.cr0.pg then whenEffectsFree (setRoot v)
  else if v.slice 0 32 != r.cr3.toBits.slice 0 32 then setRoot v
  else maybe (setRoot v)
  let loaded := (← regs).cr3
  pure fun s => { s with cr3 := loaded }

/-- The bits of the register above the slot are any value if `free`, else those of `fill`. -/
def widen (t : Tss) (free : Sem Bool) (fill v : Bits 64) : Sem (Bits 64) := do
  let rest := 64 - t.bits
  let high ← if ← free then anyBits rest else pure (fill.slice t.bits rest)
  pure (v.splice t.bits high)

/-- Load a register from the value of its slot. Unless `free`, a 16-bit slot sets bits 16 to 31 of
a general register. -/
def assign (t : Tss) (free : Sem Bool) (v : Bits 64) : TaskField → Sem (Regs → Regs)
  | .root => loadRoot v
  | .ip => pure fun r => { r with rip := v }
  | .flags => do
    let wide ← t.widen free 0#64 v
