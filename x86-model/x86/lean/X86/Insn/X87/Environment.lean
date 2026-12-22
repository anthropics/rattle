
















      { XsaveField.stack i with offset := layout.bytes i, bytes := 10 })
     { f with lastCs := x.zext 16, lastOpcode := x.slice 16 11 },
     { f with lastData := f.lastData.splice 16 (x.slice 12 16) }]
     { f with lastData := low x, lastDs := 0#16 },
     { f with lastIp := f.lastIp.splice 16 (x.slice 12 16), lastOpcode := x.zext 11 },
     { f with lastIp := low x, lastCs := 0#16 },
    (List.range registers).map fun i =>
    (set : Bits 32 → X87 → X87) : XsaveField :=
    (set : Bits 32 → X87 → X87) : XsaveField :=
    let ds ← if (← cpu).has .x87DataOnException then anyBits 16 else do pure (← x87).lastDs
    let old ← x87
    persist fun r => { r with x87 := r.x87.keepingControl old }
    pure (layout.pointers8086 ds)
    Sem (List XsaveField) := do
   layout.field 4 (fun f => (ip f >>> 16 <<< 12) ||| f.lastOpcode.zext 32) fun x f =>
   layout.field 4 (fun f => f.lastOpcode.zext 16 ++ c.savedSelector f.lastCs) fun x f =>
   layout.field 5 (·.lastData.zext 32) fun x f => { f with lastData := x.zext 64 },
   layout.field 6 (fun f => data f >>> 16 <<< 12) fun x f =>
   layout.half 1 (·.statusWord) fun x f => { f with status := .ofBits (x.zext 16) },
   layout.half 2 (·.tagWord) fun x f => f.withTagWord (x.zext 16)]
   layout.half 5 (fun f => (data f).zext 16) fun x f =>
   layout.half 6 (fun f => c.savedSelector f.lastDs) fun x f => { f with lastDs := x.zext 16 }]
  .ofX87 (i * (layout.bits / 8)) (layout.bits / 8) 4 get set
  7 * layout.bits / 8 + 10 * registers
  [layout.field 3 (·.lastIp.zext 32) fun x f => { f with lastIp := x.zext 64 },
  [layout.half 0 (·.control.toBits) fun x f => { f with control := .ofBits (x.zext 16) },
  [layout.half 3 (fun f => (ip f).zext 16) fun x f =>
  beforeFault (restoreFields false probe (loadedFrom a fields)) do
  else do pure (layout.pointers (← cpu))
  if (← regs).in8086Mode then do
  let data := fun (f : X87) => f.lastData.zext 32 + 16#32 * ds.zext 32
  let fields ← x87Fields layout registers a .read
  let fields ← x87Fields layout registers a .write
  let ip := fun (f : X87) => f.lastIp.zext 32 + 16#32 * f.lastCs.zext 32
  let low := fun (x : Bits 32) => Bits.zext 64 (x.zext 16)
  let probe := touchX87 layout registers a .read
  let size := layout.bytes registers
  pure (layout.words ++ (← pointerFields layout) ++
  touchSmallArea a kind size [(0, layout.bits / 8), (size - 1, 1)]
  touchX87 layout registers a .write
  void (linearAligned a.seg (← effectiveAddress a) (layout.bits / 8) kind)
  whenShownIf .x87AreaAlignmentChecked (registers != 0 && checksAlignment (← regs)) alignmentFault
  writeArea .storesReorder a (← fieldWrites (← regs) fields)
  { layout.field i (fun f => Bits.allOnes 16 ++ get f) set with used := 2 }
  | .b16 => 16
  | .b32 => 32
-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-! The x87 state in memory. SDM 1 8.1.10, APM 2 11.4.4. -/
/-- A fault may leave a new status, but unmasks no exception. SDM 2 FLDENV. -/
/-- A field whose upper half is reserved, and usually all ones. -/
/-- Field `i` of seven. The narrow layout has the low half of each. -/
/-- If the data offset is recorded only for exceptions, its selector may have moved on. -/
/-- The 8086 modes store linear addresses, each split over two fields, restored low part first. -/
/-- The environment, followed by the top `registers` of the stack, which are not all aligned.
/-- The length of the environment and the top `registers` of the stack. -/
@[expose] public section
abbrev X87Layout.bits : X87Layout → Nat
def execFninit : Sem Unit := setX87 fun f => { X87.initial with reg := f.reg }
def pointerFields (layout : X87Layout) : Sem (List XsaveField) := do
def restoreX87 (layout : X87Layout) (registers : Nat) (a : Address) : Sem Unit := do
def saveX87 (layout : X87Layout) (registers : Nat) (a : Address) : Sem Unit := do
def touchX87 (layout : X87Layout) (registers : Nat) (a : Address) (kind : AccessKind) : Sem Unit :=
def x87Fields (layout : X87Layout) (registers : Nat) (a : Address) (kind : AccessKind) :
def X87Layout.bytes (layout : X87Layout) (registers : Nat) : Nat :=
def X87Layout.field (layout : X87Layout) (i : Nat) (get : X87 → Bits 32)
def X87Layout.half (layout : X87Layout) (i : Nat) (get : X87 → Bits 16)
def X87Layout.pointers (layout : X87Layout) (c : CpuModel) : List XsaveField :=
def X87Layout.pointers8086 (layout : X87Layout) (ds : Bits 16) : List XsaveField :=
def X87Layout.words (layout : X87Layout) : List XsaveField :=
end X86.Insn
module
namespace X86.Insn
open Sem
public import X86.Insn.X87.Stack
public import X86.Insn.Xsave.Area
SDM 3A 7.15, vector 17. -/
