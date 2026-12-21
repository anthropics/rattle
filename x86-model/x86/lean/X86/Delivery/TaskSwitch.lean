-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
module

public import X86.Sem.Breakpoint
public import X86.Delivery.Gate
public import X86.Delivery.TaskShadow

/-! A task switch checks the new task's descriptor, exchanges the registers with memory, and then
loads the new segments. A fault in the last part belongs to the new task.
SDM 3A 10.3, APM 2 12.3.2. -/

@[expose] public section
namespace X86
open Sem

/-- What causes the switch. `resume` is IRET. -/
inductive TaskSwitch
  | jump | call | resume
  | interrupt (e : Interrupt) (errorCode : Option (Bits 64))

namespace TaskSwitch

def external : TaskSwitch → Bool
  | .interrupt e _ => e.setsExt
  | _ => false

/-- INT1 is an instruction, though its faults are marked external. -/
def byInstruction : TaskSwitch → Bool
  | .interrupt (.exception (.debug .int1)) _ => true
  | how => !how.external

def request (s : Selector) (r : Regs) : TaskSwitch → TaskRequest
  | .call => ⟨s, .call, none, r⟩
  | .resume => ⟨s, .iret, none, r⟩
  | .jump => ⟨s, .jump, none, r⟩
  | .interrupt _ code => ⟨s, .gate, code, r⟩

def expected : TaskSwitch → Bits 5
  | .resume => Descriptor.busyTask
  | _ => Descriptor.availableTask

/-- The slots of a 16-bit task end at 2BH, but SDM 3A 10.6 asks for 2CH. -/
def leastLimit : Size16To32 → Sem Nat
  | .b16 => do return if ← showsBare .taskEffectsFree then 0x2C else 0x2B
  | .b32 => do return if (← regs).cr4.cet then 0x6B else 0x67

/-- A refused task raises #TS on IRET and #GP otherwise. SDM 3A Table 10-1. -/
def refuse {α : Type} (code : ErrorCode) : TaskSwitch → Sem α
  | .resume => do
    raiseIf (← shows .taskIretRaisesGp) (.generalProtection code)
    raise (.invalidTss code)
  | _ => raise (.generalProtection code)

def popsShadow (r : Regs) : TaskSwitch → Bool
  | .resume => r.shadowActive
  | _ => false

/-- The order of the checks depends on the processor. A host may see the switch before those for
shadow stacks (SDM 3C 28.4.2). -/
def admit (how : TaskSwitch) (s : Selector) : Sem Tss := do
  let code : ErrorCode := ⟨.segment s, how.external⟩
  when s.isLocal (how.refuse code)
  match ← findDescriptor s 0 with
  | none => how.refuse code
  | some d => do
    let r ← regs
    stuckIf (r.cr4.cet && d.hasType r how.expected && (← quirk .taskSwitchBreaksShadow))
    let checks : List (Bool × Sem Unit) := [(!d.hasType r how.expected, how.refuse code),
      (!d.present, raise (.segmentNotPresent code)),
      (d.limit.toNat <ᵇ (← leastLimit d.systemSize), raise (.invalidTss code))]
    let shadow : List (Bool × Sem Unit) :=
      [(r.cr4.cet && d.systemSize == .b16, raise (.invalidTss code)),
       (how.popsShadow r && r.ssp.toNat % 8 != 0, raise r.tr.invalidTss)]
    -- An SVM host may also see it before the check of the limit.
    let first := if r.virt.inSvmGuest then checks.take 2 else checks
    when ((checks ++ shadow).any (·.1) && !first.any (·.1))
      (maybe (notifyHost (.taskSwitch (how.request s r))))
    Sem.forM (·.2) (← lift (Prog.permute ((checks ++ shadow).filter (·.1))))
    pure ⟨d.systemSegment s, d.systemSize⟩

/-- A descriptor that changed since it was checked may be refused. Only a change of its busy bit
is modelled. -/
def checkUnchanged (new : Tss) : Sem Unit := maybe do
  let now := (← readDescriptor new.selector 0 false).systemSegment new.selector
  let other := now.table.base != new.table.base || now.table.limit != new.table.limit
    || now.accessRights.setBit 1 true != new.accessRights.setBit 1 true
  maybe (stuckIf other)
  raiseIf (other || now.accessRights != new.accessRights) new.selector.refused

def markEntered (new : Tss) : Sem Unit := do
  checkUnchanged new
  markTaskBusy new.selector

/-- The busy bits and the link to the caller. A return may mark its busy target again. -/
def links (old new : Tss) : TaskSwitch → List (Sem Unit)
  | .jump => [markEntered new, old.release]
  | .resume => [old.release, checkUnchanged new, maybe (void (markBusy new.selector true))]
  | _ => [markEntered new, new.writeSelector 0 old.selector]

def unlinks (old new : Tss) : TaskSwitch → List (Sem Unit)
  | .jump => [markTaskBusy old.selector, new.release]
  | .resume => [markTaskBusy old.selector]
  | _ => [new.release]

/-- The last byte that the new task must have may be checked for reading. -/
def probeEnd (new : Tss) : Sem Unit := do
  let last := min (← leastLimit new.size) new.table.limit.toNat
  maybe (void (new.table.locate last 1 .read new.invalidTss))

def writes (how : TaskSwitch) (old new : Tss) : List (Sem Unit) :=
  old.probe :: new.probe :: probeEnd new :: old.slots.map (fun x => old.save x.1 x.2)
    ++ how.links old new

def unchanged (m : Sem Unit) : Sem (Regs → Regs) := do
  m
  pure fun r => r

/-- The shadow frame that IRET pops, if any. The old task may be saved first. -/
def leaveShadow (how : TaskSwitch) (old new : Tss) : Sem (Option ShadowFrame) := do
  if how.popsShadow (← regs) then do
    Sem.forM maybe (how.writes old new)
    new.unwindShadow
  else pure none

/-- The accesses may come in any order, and CR3 changes among them (SDM 3B 25.28.3). For both
vendors they are listed in AMD's order, which reads the first field (CR3 in a 32-bit task) once
early and again last. Returns the trap bit. -/
def exchange (how : TaskSwitch) (old new : Tss) : Sem Bool := do
  let reads := (new.slots.drop 1 ++ new.slots.take 1).map fun x => new.restore x.1 x.2
  let early ← anyBool
  let trap ← if early then new.trapsOnEntry 32 else pure false
  parModifyLocking ((how.writes old new ++ [void (new.read Tss.firstField)]).map unchanged ++ reads)
  if early then pure trap else new.trapsOnEntry 32

/-- A call or interrupt sets NT. A jump may clear it, since SDM 3A 10.4 has it both cleared and
loaded. A return from above level 0 may clear VM, which only SDM 3B 23.3.1.3 requires. -/
def switchFlags : TaskSwitch → Sem Unit
  | .jump => Tss.whenEffectsFree (setSystemFlags fun f => { f with nt := false })
  | .resume => do
    when ((← regs).cpl != ring0)
      (Tss.whenEffectsFree (setSystemFlags fun f => { f with vm := false }))
  | _ => setSystemFlags fun f => { f with nt := true }
