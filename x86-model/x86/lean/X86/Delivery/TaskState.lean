






























    (fieldsAfterRoot Seg.all)
    ++ segments.map .selector ++ [.localTable]
    checkedSegment s seg
    if strict then loadData seg s else loadSegment s false Segment.readable .segmentNotPresent
    let d ← readDescriptor s 0 false
    let kind ← anyOf x.kind [.unusable]
    let strict ← if s.isNull then pure true else anyBool
    let system := { SystemFlags.ofBits wide with vm := (SystemFlags.ofBits v).vm }
    let wide ← t.widen free 0#64 v
    let wide ← t.widen free 0xFFFFFFFF#64 v
    let x := (← regs).ldtr
    loadLocal Descriptor.present
    loadStack s
    maybe (void (loadSegment s false Segment.writable .stackFault))
    modifyRegs fun r => { r with ldtr := d.systemSegment s }
    pure ((← load n (← t.locate t.afterFields n .read)).bit 0)
    pure fun r => r.setSegment seg { r.segment seg with selector := .ofBits (v.slice 0 16) }
    pure fun r => r.setSegment seg { x with kind := kind }
    pure fun r => { r with flags := .ofBits v, systemFlags := system }
    pure fun r => { r with gpr := r.gpr.set g wide }
    pure fun r => { r with ldtr := x }
    pure fun r => { r with ldtr.selector := .ofBits (v.slice 0 16) }
    raiseIf (d.type != Descriptor.localTable || !present d) invalid
    when s.isLocal (loadLocal fun _ => true)
  (List.range' firstField t.fields.length).zip t.fields
  [.ip, .flags] ++ (List.range 8).map (fun i => .general (.ofNumber i))
  ask (.changeTlb (.invpcidContext 0#12))
  deriving DecidableEq
  dropPdptes
  else if v.slice 0 32 != r.cr3.toBits.slice 0 32 then setRoot v
  else maybe (setRoot v)
  if !r.cr0.pg then whenEffectsFree (setRoot v)
  if s.isNull then modifyRegs fun r => { r with ldtr := .empty s } else do
  if t.selector.isNull then maybe clear else clear
  if t.size == .b16 then pure false else do
  if ← anyBool then enterSegment seg else do
  keepPdptes top
  let clear := void (markBusy { t.selector with isLocal := false } false)
  let count := if t.size == .b16 then t.afterFields else t.afterFields + 1
  let cpl ← anyOf ring3 (if (← regs).inV86Mode then [] else others)
  let d : Descriptor := ⟨← anyBits 64⟩
  let extra := if t.size == .b16 then enterUnsaved else enterSegment
  let high ← if ← free then anyBits rest else pure (fill.slice t.bits rest)
  let invalid := Exception.invalidTss ⟨.segment s, false⟩
  let kept := if ← showsBare .taskEffectsFree then used else v
  let loaded := (← regs).cr3
  let old := (← regs).segment seg
  let others := [(← startRegs).cpl, (← regs).cpl]
  let r ← regs
  let r ← regs
  let rest := 64 - t.bits
  let s := (r.segment seg).selector
  let s := (← regs).ldtr.selector
  let table : Descriptor := ⟨← anyBits 64⟩
  let table : Sem (Regs → Regs) := scratch do
  let top ← pdptes (← regs).paging
  let used := v.splice 0 (v.slice 0 12 &&& usedRootBits (← regs).paging)
  let x := (← regs).segment seg
  let x ← anyOf old [d.segment old.selector, { d.segment old.selector with limit := old.limit }]
  let x ← if r.inV86Mode then pure (.v86 s) else do
  match t.size with
  maybe (void (t.locate 0 (count * t.bits) .write))
  modifyRegs fun r => { r with ldtr := table.systemSegment r.ldtr.selector, cpl := cpl }
  parModifyLocking (table :: [Seg.es, .cs, .ss, .ds].map enterSegment ++ [Seg.fs, .gs].map extra)
  persist fun r => { r with cr3 := .ofBits kept }
  pure (v.splice t.bits high)
  pure fun r => r.setSegment seg x
  pure fun s => { s with cr3 := loaded }
  raiseIf s.isLocal invalid
  Sem.forM (fun f => do modifyRegs (← t.assign (pure true) (Bits.zext 64 (← anyBits 32)) f))
  Sem.forM forgetSegment Seg.all
  setSegment seg (if d.present then x else { x with kind := .unusable })
  stuckUnless (← badPdptes (← regs).paging top).isEmpty
  t.assign (showsBare .taskEffectsFree) (← t.readField slot f) f
  when (used != v && (← quirk .unusedControlBitsLoose)) (whenEffectsFree gp)
  | .b16 => fieldsAfterRoot [.es, .cs, .ss, .ds]
  | .b32 => .root :: fieldsAfterRoot Seg.all
  | .cs => loadSegment s false (fun d => d.isCode && d.runsAt s.rpl) .segmentNotPresent
  | .flags => do
  | .flags => do t.write slot (← regs).rflags
  | .general g => do
  | .general g => do t.write slot (← gpr g)
  | .ip => do t.write slot (← regs).rip
  | .ip => pure fun r => { r with rip := v }
  | .localTable =>
  | .localTable => do whenEffectsFree (t.writeSelector slot (← regs).ldtr.selector)
  | .localTable | .selector _ => do return Bits.zext 64 (← t.readSelector slot).toBits
  | .root => do whenEffectsFree (t.write slot (← regs).cr3.toBits)
  | .root => loadRoot v
  | .selector seg =>
  | .selector seg => do t.writeSelector slot ((← regs).segment seg).selector
  | .ss => do
  | _ => t.read slot
  | general (g : Gpr)
  | root | ip | flags | localTable
  | seg => do
  | selector (seg : Seg)
-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-! The registers that a task switch saves in one task-state segment and loads from another.
/-- A null selector may have nothing to update. The selector's table bit is ignored. -/
/-- A segment that the task does not hold may be loaded again, kept or made unusable. -/
/-- After a late fault only the selectors are known, and the level only in virtual-8086 mode.
/-- All the slots may be checked for writing. A 32-bit task has one more, with the trap bit. -/
/-- An absent stack may be reported before its level is checked. APM 2 8.2.11 lists no privilege
/-- An effect of a task switch that a manual allows and not every chip has. -/
/-- Any value in the registers a 32-bit task holds, other than CR3. -/
/-- CR3 and the local table are saved by APM 2 12.3.1 but not by APM 2 12.2.4. -/
/-- Load a register from the value of its slot. Unless `free`, a 16-bit slot sets bits 16 to 31 of
/-- Reads `n` bits of the slot. -/
/-- Takes effect at once. The SDM skips the load if paging is off or nothing changes. -/
/-- The bits of the register above the slot are any value if `free`, else those of `fill`. -/
/-- The new local table may be used before it is found to be absent. -/
/-- The order of the checks depends on the processor. -/
/-- The registers follow the link and the three stacks. -/
/-- The registers in slot order. -/
/-- Unused bits may fault as in a move to CR3. Reserved bits in the top entries of PAE paging are
@[expose] public section
a general register. -/
abbrev firstField : Nat := 7
check for data. -/
def afterFields (t : Tss) : Nat := firstField + t.fields.length
def assign (t : Tss) (free : Sem Bool) (v : Bits 64) : TaskField → Sem (Regs → Regs)
def checkedSegment (s : Selector) : Seg → Sem Segment
def enterSegment (seg : Seg) : Sem (Regs → Regs) := do
def enterSegments (t : Tss) : Sem Unit :=
def enterUnsaved (seg : Seg) : Sem (Regs → Regs) := do
def fields (t : Tss) : List TaskField :=
def fieldsAfterRoot (segments : List Seg) : List TaskField :=
def forgetFields (t : Tss) : Sem Unit :=
def forgetSegment (seg : Seg) : Sem Unit := do
def forgetSegments : Sem Unit := do
def loadLocal (present : Descriptor → Bool) : Sem Unit := do
def loadRoot (v : Bits 64) : Sem (Regs → Regs) := scratch do
def probe (t : Tss) : Sem Unit :=
def readField (t : Tss) (slot : Nat) : TaskField → Sem (Bits 64)
def release (t : Tss) : Sem Unit :=
def restore (t : Tss) (slot : Nat) (f : TaskField) : Sem (Regs → Regs) := do
def save (t : Tss) (slot : Nat) : TaskField → Sem Unit
def setRoot (v : Bits 64) : Sem Unit := do
def slotOf (t : Tss) (f : TaskField) : Nat := firstField + (t.fields.takeWhile (· != f)).length
def slots (t : Tss) : List (Nat × TaskField) :=
def trapsOnEntry (t : Tss) (n : Nat) : Sem Bool := do
def whenEffectsFree (m : Sem Unit) : Sem Unit := do when (← showsBare .taskEffectsFree) m
def widen (t : Tss) (free : Sem Bool) (fill v : Bits 64) : Sem (Bits 64) := do
end Tss
end X86
inductive TaskField
module
namespace Tss
namespace X86
not modelled. -/
open Sem
public import X86.Delivery.Tss
public import X86.Sem.PageRoot
SDM 3A 10.2.1 and 10.3, APM 2 12.2.4 and 12.3.2. -/
SDM 3A 7.15 (vector 10) and 3B 23.2.7, APM 2 8.10.1. -/
