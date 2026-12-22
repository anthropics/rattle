






































       (how.popsShadow r && r.ssp.toNat % 8 != 0, raise r.tr.invalidTss)]
      (!d.present, raise (.segmentNotPresent code)),
      (d.limit.toNat <ᵇ (← leastLimit d.systemSize), raise (.invalidTss code))]
      (maybe (notifyHost (.taskSwitch (how.request s r))))
      (Tss.whenEffectsFree (setSystemFlags fun f => { f with vm := false }))
      [(r.cr4.cet && d.systemSize == .b16, raise (.invalidTss code)),
     (maybe (modifyRegs fun r => { r with cr3 := .ofBits (r.cr3.toBits.splice 32 0#32) })),
    ++ how.links old new
    -- An SVM host may also see it before the check of the limit.
    -- CS may keep its hidden part.
    commit
    how.failLate before trap e
    how.failLate before trap e.inTask
    let checks : List (Bool × Sem Unit) := [(!d.hasType r how.expected, how.refuse code),
    let first := if r.virt.inSvmGuest then checks.take 2 else checks
    let n ← anyOf new.bits [stackBits r, if r.mode == .protected32 then 32 else 16]
    let r ← regs
    let r ← regs
    let root := Bits.zext 64 (← anyBits 32)
    let shadow : List (Bool × Sem Unit) :=
    maybe (persist fun r => { r with cs := { before.cs with selector := r.cs.selector } })
    moveStack (-Bits.ofNat 64 (n / 8))
    new.unwindShadow
    persist fun s => { s with cr3 := .ofBits root }
    pure ⟨d.systemSegment s, d.systemSize⟩
    raise (.invalidTss code)
    raiseIf (← shows .taskIretRaisesGp) (.generalProtection code)
    Sem Unit := do
    Sem α := do
    Sem.forM (·.2) (← lift (Prog.permute ((checks ++ shadow).filter (·.1))))
    Sem.forM maybe (how.writes old new)
    store (← frameSlot (← anyBool) n 1) (Bits.zext n code)
    stuckIf (r.cr4.cet && d.hasType r how.expected && (← quirk .taskSwitchBreaksShadow))
    Tss.forgetSegments
    unchanged (maybe (void (attempt m))))
    when ((checks ++ shadow).any (·.1) && !first.any (·.1))
    when ((← regs).cpl != ring0)
    || now.accessRights.setBit 1 true != new.accessRights.setBit 1 true
   how.parkShadow before, clearLocalBreakpoints,
   modifyRegs fun r => { r with cpl := if r.inV86Mode then ring3 else r.cs.selector.rpl },
   modifyRegs fun r => { r with cr0.ts := true },
   when (before.cr3.toBits >>> 32 != 0#64)
   when (new.size == .b16) (Sem.forM (fun seg => maybe (dropSegment seg)) [.fs, .gs])]
  [modifyRegs fun r => { r with tr := new },
  checkUnchanged new
  commit
  commit
  commit
  else pure none
  how.abandon old new
  how.fail trap e
  how.fail trap fault
  how.loseRegisters new
  how.pushErrorCode new
  how.switchFlags
  if early then pure trap else new.trapsOnEntry 32
  if how.popsShadow (← regs) then do
  if ← anyBool then new.trapsOnEntry 16 else pure trap
  let before ← regs
  let before ← regs
  let before ← regs
  let code : ErrorCode := ⟨.segment s, how.external⟩
  let control := (← regs).debug.dr7.clearLocal count
  let count := if ← showsBare .taskEffectsFree then 4 else 5
  let early ← anyBool
  let fault ← anyOf e.inTask [e, e.withoutIndex]
  let frame ← onFault (how.leaveShadow old new) (how.failEarly old new)
  let last := min (← leastLimit new.size) new.table.limit.toNat
  let new ← how.admit s
  let now := (← readDescriptor new.selector 0 false).systemSegment new.selector
  let old ← Tss.current
  let other := now.table.base != new.table.base || now.table.limit != new.table.limit
  let r ← regs
  let r ← regs
  let reads := (new.slots.drop 1 ++ new.slots.take 1).map fun x => new.restore x.1 x.2
  let reads := new.slots.map fun x => void (new.restore x.1 x.2)
  let stepped := (← startRegs).systemFlags.tf || (← regs).systemFlags.tf
  let target := maybe (checkTarget (← regs).rip)
  let trap ← if early then new.trapsOnEntry 32 else pure false
  let trap ← if ← anyBool then onFault (new.trapsOnEntry 32) fun _ => pure false else pure false
  let trap ← onFault (how.exchange old new) (how.failEarly old new)
  let traps ← onFault (how.start new trap) fun e => do
  let undo := ask (.persist fun r => { r with cr3 := before.cr3 }) :: how.unlinks old new
  let v ← anyBits 64
  m
  markTaskBusy new.selector
  match how with
  match ← findDescriptor s 0 with
  maybe (persist fun r => { r with debug.dr7 := before.debug.dr7 })
  maybe (persist fun r => { r with delivering := some .benign })
  maybe (stuckIf other)
  maybe (void (new.table.locate last 1 .read new.invalidTss))
  maybe commit
  maybe do
  maySkip do raise (← how.marked fault)
  modifyRegs fun r => { r with debug.dr7 := control }
  new.forgetFields
  notifyHost (.taskSwitch (how.request s before))
  notifyHost .delivered
  old.probe :: new.probe :: probeEnd new :: old.slots.map (fun x => old.save x.1 x.2)
  onFault (how.startShadow new before frame) (how.failLate before trap)
  onFault new.enterSegments fun e => do
  parModify ((how.writes old new ++ reads ++ undo).map fun m =>
  parModifyLocking ((how.writes old new ++ [void (new.read Tss.firstField)]).map unchanged ++ reads)
  persist fun r => { r with gpr := r.gpr.set g v }
  persist fun r => { setDue .perhaps r with interruptShadow := .movSs }
  persist fun saved => { r with cr3 := saved.cr3 }
  pure (e.withExternal (how.external && (← anyBool)))
  pure fun r => r
  raise (← how.marked e)
  raiseIf (other || now.accessRights != new.accessRights) new.selector.refused
  raiseIf (r.inV86Mode && r.userCetEnabled) new.invalidTss
  raiseIf traps (.debug .taskSwitch)
  reportDebug (.exception (.debug .taskSwitch))
  Sem.forM id (how.install new before)
  Sem.forM maybe (how.install new before)
  stuckIf (how.byInstruction && stepped && s.index == old.selector.index)
  target
  target
  Tss.forgetSegments
  when (traps && stepped) (Tss.whenEffectsFree (reportDebug (.exception (.debug .singleStep))))
  when e.protectionIndex.isSome (Sem.forM loseGpr [.r8, .r9, .r10, .r11])
  when how.byInstruction (fence .discardRewritten)
  when old.readOnly (maybe do raise (← how.marked (.generalProtection .zero)))
  when s.isLocal (how.refuse code)
  when trap (maybe postponeTrap)
  | .b16 => do return if ← showsBare .taskEffectsFree then 0x2C else 0x2B
  | .b32 => do return if (← regs).cr4.cet then 0x6B else 0x67
  | .call => ⟨s, .call, none, r⟩
  | .interrupt (.exception (.debug .int1)) _ => true
  | .interrupt _ (some code) => do
  | .interrupt _ code => ⟨s, .gate, code, r⟩
  | .interrupt e _ => e.setsExt
  | .jump => [markEntered new, old.release]
  | .jump => [markTaskBusy old.selector, new.release]
  | .jump => new.claimShadowStack none
  | .jump => pure ()
  | .jump => Tss.whenEffectsFree (setSystemFlags fun f => { f with nt := false })
  | .jump => ⟨s, .jump, none, r⟩
  | .resume => [markTaskBusy old.selector]
  | .resume => [old.release, checkUnchanged new, maybe (void (markBusy new.selector true))]
  | .resume => Descriptor.busyTask
  | .resume => do
  | .resume => do
  | .resume => r.shadowActive
  | .resume => Tss.restoreShadow frame
  | .resume => when before.shadowActive (setSsp 0#64)
  | .resume => ⟨s, .iret, none, r⟩
  | _ => [markEntered new, new.writeSelector 0 old.selector]
  | _ => [new.release]
  | _ => Descriptor.availableTask
  | _ => do when ((← hadShadow before) && (← leavesUser before)) (saveUserSsp before)
  | _ => false
  | _ => false
  | _ => new.claimShadowStack (some before)
  | _ => pure ()
  | _ => raise (.generalProtection code)
  | _ => setSystemFlags fun f => { f with nt := true }
  | how => !how.external
  | interrupt (e : Interrupt) (errorCode : Option (Bits 64))
  | jump | call | resume
  | none => how.refuse code
  | some d => do
-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-! A task switch checks the new task's descriptor, exchanges the registers with memory, and then
/-- A bad target faults before the push, after it, or when it is fetched. The trap bit may be
/-- A call or interrupt sets NT. A jump may clear it, since SDM 3A 10.4 has it both cleared and
/-- A descriptor that changed since it was checked may be refused. Only a change of its busy bit
/-- A fault in the exchange belongs to either task. A protection fault is reported as itself,
/-- A fault in the new task. The manuals do not say whether the delivery that asked for the
/-- A refused task raises #TS on IRET and #GP otherwise. SDM 3A Table 10-1. -/
/-- After a fault in the exchange its other accesses may still happen, and the busy bits and CR3
/-- Any part of the new task may have been loaded, or lost. SDM 3A 10.3. -/
/-- INT1 is an instruction, though its faults are marked external. -/
/-- Let the trap wait for the handler of a fault, as it does after a load of SS. -/
/-- The accesses may come in any order, and CR3 changes among them (SDM 3B 25.28.3). For both
/-- The busy bits and the link to the caller. A return may mark its busy target again. -/
/-- The changes to registers that the new task does not hold. CR3 may lose its upper half. -/
/-- The four local enables, and usually the unused fifth. -/
/-- The last byte that the new task must have may be checked for reading. -/
/-- The local breakpoints may not have been cleared yet. -/
/-- The order of the checks depends on the processor. A host may see the switch before those for
/-- The shadow frame that IRET pops, if any. The old task may be saved first. -/
/-- The slots of a 16-bit task end at 2BH, but SDM 3A 10.6 asks for 2CH. -/
/-- The trap on entry may also report a single step. Single-stepping a switch from a task to
/-- The width follows the task, its stack or its code, and the AC flag may be ignored.
/-- What causes the switch. `resume` is IRET. -/
@[expose] public section
def abandon (how : TaskSwitch) (old new : Tss) : Sem Unit := scratch do
def admit (how : TaskSwitch) (s : Selector) : Sem Tss := do
def byInstruction : TaskSwitch → Bool
def checkUnchanged (new : Tss) : Sem Unit := maybe do
def clearLocalBreakpoints : Sem Unit := do
def exchange (how : TaskSwitch) (old new : Tss) : Sem Bool := do
def expected : TaskSwitch → Bits 5
def external : TaskSwitch → Bool
def fail {α : Type} (how : TaskSwitch) (trap : Bool) (e : Exception) : Sem α := do
def failEarly {α : Type} (how : TaskSwitch) (old new : Tss) (e : Exception) : Sem α := do
def failLate {α : Type} (how : TaskSwitch) (before : Regs) (trap : Bool) (e : Exception) :
def install (how : TaskSwitch) (new : Tss) (before : Regs) : List (Sem Unit) :=
def leastLimit : Size16To32 → Sem Nat
def leaveShadow (how : TaskSwitch) (old new : Tss) : Sem (Option ShadowFrame) := do
def links (old new : Tss) : TaskSwitch → List (Sem Unit)
def loseGpr (g : Gpr) : Sem Unit := do
def loseRegisters (how : TaskSwitch) (new : Tss) : Sem Unit := do
def marked (how : TaskSwitch) (e : Exception) : Sem Exception := do
def markEntered (new : Tss) : Sem Unit := do
def parkShadow (before : Regs) : TaskSwitch → Sem Unit
def popsShadow (r : Regs) : TaskSwitch → Bool
def postponeTrap : Sem Unit := do
def probeEnd (new : Tss) : Sem Unit := do
def pushErrorCode (new : Tss) : TaskSwitch → Sem Unit
def refuse {α : Type} (code : ErrorCode) : TaskSwitch → Sem α
def request (s : Selector) (r : Regs) : TaskSwitch → TaskRequest
def run (how : TaskSwitch) (s : Selector) : Sem Unit := do
def start (how : TaskSwitch) (new : Tss) (trap : Bool) : Sem Bool := do
def startShadow (how : TaskSwitch) (new : Tss) (before : Regs) (frame : Option ShadowFrame) :
def switchFlags : TaskSwitch → Sem Unit
def unchanged (m : Sem Unit) : Sem (Regs → Regs) := do
def unlinks (old new : Tss) : TaskSwitch → List (Sem Unit)
def writes (how : TaskSwitch) (old new : Tss) : List (Sem Unit) :=
early and again last. Returns the trap bit. -/
end TaskSwitch
end X86
inductive TaskSwitch
is modelled. -/
itself is not modelled. -/
loaded. A return from above level 0 may clear VM, which only SDM 3B 23.3.1.3 requires. -/
loads the new segments. A fault in the last part belongs to the new task.
may be put back. SDM 3A 10.3, APM 2 8.3. -/
module
namespace TaskSwitch
namespace X86
open Sem
public import X86.Delivery.Gate
public import X86.Delivery.TaskShadow
public import X86.Sem.Breakpoint
read again last. -/
SDM 3A 10.3, APM 2 12.3.2. -/
SDM 3A 7.13. -/
shadow stacks (SDM 3C 28.4.2). -/
switch for `mayBeInNewTask`. -/
switch, even of a double fault, has ended. A benign delivery escalates nothing, and marks the
vendors they are listed in AMD's order, which reads the first field (CR3 in a 32-bit task) once
without its selector, or as an invalid task, and may lose R8 to R11. -/
