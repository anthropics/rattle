





























                          base := s.base &&& ~~~narrow }
                  base := ← disturb narrow s.base }
    (fun x => do pure { x with value := (← loadPhysical (8 * x.bytes) (a + x.offset)).zext 64 })
    (Save.gs, [0]), (Save.ldtr, [5, 6, 10]), (Save.tr, [1, 5, 6, 10])]
    (v.descriptor field).present
    (← lift (Prog.shuffle .accessesReorder xs))
    (← lift (Prog.shuffle .accessesReorder xs))
    anyOf s [{ s with spareBits := 0#16 }, cleared, { cleared with base := s.base }]
    let attributes ← disturb (~~~bitsAt [7]) (s.spareBits.zext 64)
    let extent ← disturb everyBit (s.limit.zext 64)
    pure { s with spareBits := attributes.zext 16, limit := extent.zext 32
    pure ⟨s.selector, ⟨← anyBits 64, ← anyBits 32⟩, (← anyBits 16).setBit 7 false⟩
   v.readRights field⟩
   ⟨limit field, 4, s.table.limit.zext 64⟩, ⟨base field, 8, s.table.base⟩]
  ((pack (rights r.cs) &&& codeKept ||| bitsAt [0, 4, 7]).splice 5 r.cpl).setBit 3 !r.inV86Mode
  (offset bytes : Nat)
  (v.descriptor field).present && (v.descriptor field).isSystem
  [⟨field, 2, s.selector.toBits.zext 64⟩, ⟨attrib field, 2, attributes⟩,
  [⟨limit field, 2, t.limit.zext 64⟩, ⟨limit field + 2, 2, 0#64⟩, ⟨base field, 8, t.base⟩]
  else do
  else if !(← shows .nullSegmentSavedFree) then
  else { s with kind := .dataSegment (s.spareBits.bit 14) true (s.spareBits.field 2 2 == 1) }
  if !s.usable || s.spareBits.bit 7 then s.spareBits.setBit 7 s.usable else rights s
  if !v.namesSystem field then s
  if field <ᵇ Save.fs then x &&& ~~~high32 else c.signExtend x
  if s.present then pure s else do
  if s.usable then pure s
  if ← shows .svmReportsFree then disturb bits x else pure x
  let bits := (own.map fun y => (attrib y.1, bitsAt ([8, 9, 11] ++ y.2))).lookup x.offset
  let cleared := { s with spareBits := Bits.ofFlags 16 [(14, seg == .ss)], limit := 0#32
  let found ← Sem.mapM
  let narrow := if seg == .fs || seg == .gs then 0#64 else ~~~high32
  let own := [(Save.es, [0]), (Save.ss, [0, 5, 6]), (Save.ds, [0]), (Save.fs, [0]),
  let packed := v.word (attrib field)
  let s := (← regs).segment seg
  let s := v.readSegment c field
  let x := v.word (base field)
  packed.slice 8 4 ++ 0#4 ++ packed.slice 0 8
  pure (fill 0#16384 found)
  pure { x with value := ← (bits.map (usual x.value)).getD (pure x.value) }
  segmentSlots x.1 (system x.2) (pack (heldRights x.2))
  Sem.forM (fun x => store (List.range' (a + x.offset) x.bytes) x.value)
  Sem.mapM (fun x => do pure { x with value := ← disturb everyBit x.value }) xs
  value : Bits 64
  Virt.segment (v.word field) (v.readBase c field) (v.word (limit field)) (v.readRights field)
  void (physical a 0)
  xs.foldl (fun w x => w.splice (8 * x.offset) (x.value.zext (8 * x.bytes))) v
  ⟨.ofBits (v.slice (8 * field) 16), ⟨v.readBase c field, v.slice (8 * limit field) 32⟩,
  ⟨v.readBase c field, v.slice (8 * limit field) 16⟩
-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-! Fields of a VMCB in memory, and the form of segments there. APM 2 15.5.1 and Appendix B. -/
/-- `x`, or unusually `x` with any of `bits` changed. -/
/-- A block leaves out the limit bits in the middle of a descriptor's attributes. -/
/-- A block that holds only what memory has in the slots `xs`. -/
/-- A descriptor with the attributes of the field. -/
/-- A segment that was loaded absent or with a system type holds all its attributes. -/
/-- A segment with a system type allows reads and writes. -/
/-- A value for the low bytes of the word at an offset. -/
/-- CS is saved as accessed and present at the current level, and as data in virtual-8086 mode. -/
/-- Of a null segment the selector and a 64-bit base are certain. A cleared SS is big. -/
/-- The attributes of CS that are saved as they are: R, L and D. -/
/-- The attributes that the processor need not keep: AVL, L and G, A of data, the level of SS, and
/-- The bases of ES, CS, SS and DS have 32 bits. APM 2 Table B-2. -/
/-- The limit has 16 bits, in a field of 32. -/
@[expose] public section
def codeAttributes (r : Regs) : Bits 64 :=
def codeKept : Bits 64 := bitsAt [1, 9, 10]
def dataSlots (x : Nat × Segment) : List Slot :=
def descriptor (v : Vmcb) (field : Nat) : Descriptor := ⟨(v.readRights field).zext 64 <<< 40⟩
def fill (v : Vmcb) (xs : List Slot) : Vmcb :=
def heldRights (s : Segment) : Bits 16 :=
def injected (v : Vmcb) : EventWord := v.word eventInj
def loadLike (a : PAddr) (xs : List Slot) : Sem Vmcb := do
def namesSystem (v : Vmcb) (field : Nat) : Bool :=
def pack (rights : Bits 16) : Bits 64 := Bits.zext 64 (rights.slice 12 4 ++ rights.slice 0 8)
def readBase (v : Vmcb) (c : CpuModel) (field : Nat) : Bits 64 :=
def readData (v : Vmcb) (c : CpuModel) (field : Nat) : Segment :=
def readRights (v : Vmcb) (field : Nat) : Bits 16 :=
def readSegment (v : Vmcb) (c : CpuModel) (field : Nat) : Segment :=
def readSystem (v : Vmcb) (c : CpuModel) (field : Nat) : SystemSegment :=
def readTable (v : Vmcb) (c : CpuModel) (field : Nat) : TableRegister :=
def savedSegment (seg : Seg) : Sem Segment := do
def savedTable (s : SystemSegment) : Sem SystemSegment :=
def scrambled (xs : List Slot) : Sem (List Slot) :=
def segmentSlots (field : Nat) (s : SystemSegment) (attributes : Bits 64) : List Slot :=
def storeSlots (a : PAddr) (xs : List Slot) : Sem Unit := do
def tableSlots (field : Nat) (t : TableRegister) : List Slot :=
def unobserved (x : Slot) : Sem Slot := do
def usual (x bits : Bits 64) : Sem (Bits 64) := do
def words (xs : List (Nat × Bits 64)) : List Slot := xs.map fun x => ⟨x.1, 8, x.2⟩
end Vmcb
end X86
module
namespace Vmcb
namespace X86
open Insn Sem
open Virt
public import X86.Virt.Rights
public import X86.Virt.Svm.Space
structure Slot where
the level, size and busy bit of tables. -/
