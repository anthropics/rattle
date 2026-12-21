-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
module

public import X86.Insn.Xsave.Area
public import X86.Machine.Guest.SvmRoute
public import X86.Virt.Svm.Swap

/-! #VMEXIT. APM 2 15.6 to 15.8 and 15.14.3, APM 3 VMRUN. -/

@[expose] public section
namespace X86
open Insn Sem
namespace SvmGuest
open Virt Vmcb
variable {α : Type} (g : SvmGuest)

/-- INT1, INT3 and INTO count as exceptions. -/
def reportedKind (e : Interrupt) : EventKind :=
  if e.byInstruction && e.kind != .softwareInterrupt then .hardwareException else e.kind

def beganInjecting : Sem Bool := do
  match (← startRegs).virt.mode with
  | .svmGuest x => pure x.owesEvent
  | _ => pure false

/-- An injected event is usually reported as it was written. -/
def interrupted (during : ExitContext) : Sem EventWord :=
  match during.event with
  | some x => do
    let copied := (← beganInjecting) && !(← shows .svmReportsFree)
    let word : EventWord ← eventWord (reportedKind x.1) x.1
    let unused := if word.hasErrorCode then 0#64 else high32
    if copied then pure g.vmcb.injected
    else usual (word &&& ~~~unused) (unused ||| bitsBelow 19 <<< 12)
  | none => usual 0#64 (~~~bitsAt [31])

def leftShadow : Sem Bool := do
  pure ((← startRegs).interruptShadow != .none && (← regs).interruptShadow == .none)

/-- The shadow comes back as the delay after STI. -/
def regainShadow : Sem Unit := persist fun r => { r with interruptShadow := .sti }

/-- The shadow lasts until an event in it has been delivered. -/
def keepInterruptShadow (during : ExitContext) : Sem Unit := do
  when (during.event.isSome && (← leftShadow)) regainShadow

/-- The count, the bytes, and unusually anything after them. -/
def codeSlots (bytes : List Byte) : Sem (List Slot) := do
  let spare ← if ← shows .svmReportsFree then do pure (← anyBits 120).toBytes else pure []
  let all := Bits.ofNat 8 bytes.length :: bytes ++ spare.drop bytes.length
  pure (all.zipIdx.map fun x => ⟨instructionBytes + x.2, 1, x.1.zext 64⟩)

/-- An undefined value and `reserved` bits are usually clear. -/
def orZero (x : Option (Bits 64)) (reserved : Bits 64) : Sem (Bits 64) :=
  let free := if x.isSome then reserved else everyBit
  if free == 0#64 then pure (x.getD 0#64) else usual (x.getD 0#64) free

/-- The bits of EXITINFO1 and EXITINFO2 that carry nothing. LMSW, SMSW and CLTS name no register.
APM 2 15.8.1, 15.10.2, 15.14.1 and 15.29.9. -/
def reservedInfo (x : SvmExit) : Bits 64 × Bits 64 :=
  let unnamed := (if x.info1.any (·.msb) then 0#64 else 15#64, 0#64)
  ([(SvmExit.crRead 0, unnamed), (SvmExit.crWrite 0, unnamed), (SvmExit.cr0Selective, unnamed),
    (SvmExit.ioio, high32 ||| bitsAt [1, 13, 14, 15], 0#64),
    (SvmExit.taskSwitch, ~~~bitsBelow 16, high32 &&& ~~~bitsAt [36, 38, 44, 48]),
    (SvmExit.incompleteIpi, 0#64, 0xFFFFF000#64),
    (SvmExit.noAcceleration, ~~~0x100000FF0#64, ~~~bitsBelow 8)].lookup x.code).getD (0#64, 0#64)

def report (x : SvmExit) (event : EventWord) : Sem (List Slot) := do
  let c ← cpu
  pure (words [(exitCode, Bits.ofNat 64 x.code), (exitInfo1, ← orZero x.info1 (reservedInfo x).1),
      (exitInfo2, ← orZero x.info2 (reservedInfo x).2), (exitIntInfo, event)] ++
    slotsIf (c.has .nrips) (words [(nextRip, x.nextRip.getD 0#64)]) ++
    slotsIf (c.has .decodeAssists) (← codeSlots x.bytes))

/-- Two fields for encrypted guests may be cleared. -/
def cleared : Sem (List Slot) :=
  let fields : List Slot := [⟨vmgexitRax, 8, 0#64⟩, ⟨vmgexitCpl, 1, 0#64⟩]
  dropAny (fun _ => true) (fields.filter fun x => g.vmcb.fill [x] != g.vmcb)

/-- The control of the stack of branch records gains no reserved bit. -/
def branchStack : Sem (List Slot) := do
  let c ← cpu
  let kept := (g.vmcb.word Save.debugExtnCtl).setBit 6 true
  let records ← scrambled (slotsIf g.vmcb.swapsBranches (branchStackSlots c))
  pure (records.map fun x =>
    if c.has .lbrStack && x.offset == Save.debugExtnCtl then ⟨x.offset, 8, x.value &&& kept⟩
    else x)

/-- Unusually CS keeps more of its attributes or has any A, AVL and G, and the interrupt mask of
encrypted guests is set. -/
def openBits (x : Slot) : Sem Slot := do
  let code := (pack (rights (← regs).cs) ^^^ x.value) ||| bitsAt [0, 8, 11]
  let bits := [(attrib Save.cs, code), (interruptShadow, 2#64)].lookup x.offset
  pure { x with value := ← (bits.map (usual x.value)).getD (pure x.value) }

/-- The guest's state as an exit saves it. A virtual NMI whose delivery is cut short does not mask
the next. An unchanged field need not be written, nor the base and limit of 64-bit code. -/
