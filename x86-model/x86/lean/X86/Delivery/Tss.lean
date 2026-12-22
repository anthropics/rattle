






















      let x ← inTurn .systemChecksReorder (t.readSelector (slot + 1)) (t.read slot)
      pure (x.2, x.1)
    else inTurn .systemChecksReorder (t.read slot) (t.readSelector (slot + 1))
    maybe (raise (.invalidTss code))
    raise (.generalProtection (← anyOf code [⟨.none, external⟩]))
  (← longModeTask external).read 64 offset outside
  else setStack rsp
  if (← regs).taskUnloaded then do pure { t with size := ← anyOf .b32 [.b16] } else pure t
  if ← anyBool then store (← t.locate slot 16 .write) s.toBits else t.write slot (← padded s)
  if ← showsIf .gateLoadsWideStack (stackBits (← regs) == 16) then setGpr .rsp rsp
  let (early, ss) ← if ← quirk .taskSelectorFirst then do
  let code : ErrorCode := ⟨.segment t.selector, external⟩
  let outside := Exception.invalidTss ⟨.segment (← regs).tr.selector, external⟩
  let rsp ← loadLate early (t.read slot)
  let slot := 2 * (← regs).cpl.toNat + 1
  let t := (← regs).tr
  let t := (← regs).tr
  let t ← current
  onFault Tss.enterStack fun e => raise (e.withExternal external)
  pure (.ofBits (← load 16 (← t.locate slot 16 .read)))
  pure (Bits.zext 64 (← load t.bits (← t.locate slot t.bits .read)))
  pure t.table
  setSegment .ss (← onFault (loadStack ss) fun e => raise e.inTask)
  store (← t.locate slot t.bits .write) (Bits.zext t.bits v)
  stuckIf (!t.present && (← regs).efer.svme && !(← regs).in64BitMode)
  t.table.locate (slot * (t.bits / 8)) (n / 8) kind t.invalidTss
  tss.read 16 0x66 (.generalProtection .zero)
  when (← markBusy s true) (maybe (raise s.refused))
  whenShownIf .narrowTaskRefused (t.size == .b16 || (← regs).taskUnloaded) do
  whenShownIf .taskSelectorFillsSlot (t.size == .b32) (void (t.read (slot + 1)))
-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-! Outside long mode, a task-state segment is an array of 16- or 32-bit slots: a link to the
/-- A selector need not fill its slot. -/
/-- A stack pointer that the task holds in long mode. -/
/-- A VM entry loads the register under any selector. SDM 3C 29.3.2.2. -/
/-- Another processor may have taken the task since it was checked. Only SDM 3A 11.1.2.1 says
/-- Either size before the register is first loaded; only APM 2 14.1.3 names a size. VMLOAD can
/-- In long mode a task holds a stack pointer for each level from byte 4, and dedicated ones,
/-- Load the stack for the current level. -/
/-- Long mode may refuse a 16-bit task. AMD has one, under a null selector, until the register is
/-- The I/O map base address of a 32-bit or 64-bit task-state segment. -/
/-- The protection fault of an instruction that names a selector. -/
@[expose] public section
abbrev bits (t : Tss) : Nat := t.size.size.bits
abbrev Selector.refused (s : Selector) : Exception := .generalProtection ⟨.segment s, false⟩
calling task, a stack for each of levels 0 to 2, and the registers of the task while it is
def current : Sem Tss := do
def enterStack : Sem Unit := do
def invalidTss (t : Tss) : Exception := .invalidTss ⟨.segment t.selector, false⟩
def locate (t : Tss) (slot n : Nat) (kind : AccessKind) : Sem Loc :=
def read (t : Tss) (slot : Nat) : Sem (Bits 64) := do
def readSelector (t : Tss) (slot : Nat) : Sem Selector := do
def Regs.taskUnloaded (r : Regs) : Bool := r.tr.selector.isNull && !r.virt.inVmxGuest
def Sem.longModeStack (offset : Nat) (external : Bool) : Sem (Bits 64) := do
def Sem.longModeTask (external : Bool) : Sem SystemTable := do
def Sem.markTaskBusy (s : Selector) : Sem Unit := do
def Sem.switchStack (external : Bool) : Sem Unit :=
def SystemTable.ioMapBase (tss : SystemTable) : Sem (Bits 16) :=
def Tss.dedicatedSlot (stack : Bits 3) : Nat := 28 + 8 * stack.toNat
def Tss.levelSlot (cpl : Bits 2) : Nat := 4 + 8 * cpl.toNat
def write (t : Tss) (slot : Nat) (v : Bits 64) : Sem Unit := do
def writeSelector (t : Tss) (slot : Nat) (s : Selector) : Sem Unit := do
end Tss
end X86
first loaded. APM 2 12.2.2 and 14.1.3. -/
load one that is not present, which matters outside 64-bit mode. -/
module
namespace Tss
namespace X86
numbered 1 to 7, from byte 36. -/
open Sem
public import X86.Sem.Fault
public import X86.Sem.SegmentLoad
suspended. SDM 3A 10.2.1 and 10.6, APM 2 12.2.4. -/
that the bit is tested as it is set. -/
