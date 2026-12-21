






























                      vmcb := g.vmcb.setFlag vNmiMask (masks || g.vmcb.flag vNmiMask) }
      (g.exit (.plain SvmExit.ferrFreeze) during)
      g.exit ⟨SvmExit.pmlFull, some (← anyBits 64), some (← anyBits 64), none, []⟩ during
      let noise ← anyBits 120
      Physical.aligned (loc.headD 0) loc.length)
      pure (noise.toBytes.take (← anyUpTo (left + 1)))
      pure []
      stuckUnless (f.cause != .apicPage && f.cause != .misplaced)
    (persist fun r => { r with debug.debugCtl := old })
    [(4, x.source == .iret), (6, x.source == .jump), (12, x.errorCode.isSome), (16, rf)]
    asDelivered e
    asDelivered e
    asDelivered e
    codeBytes strict (← regs).rip count.toNat
    Delivery.afterHiddenExit
    Delivery.afterHiddenExit
    else injectException event
    g.abandon
    g.acknowledge
    g.answerDoorbell false
    g.asInstruction (guestInt (software .interrupt))
    g.exit (.plain SvmExit.shutdown) during
    g.exit { SvmExit.plain code with info1 := ← reportedError during e } during
    g.pagingExit during acc code (← Delivery.pageFaultCode acc cause) (← withoutTag address)
    g.pagingExit during acc SvmExit.nestedFault (← f.errorCode (← regs).paging) (← f.reported)
    g.startEvent
    if a.isPageFault then look ⟨.read, .user, fetch.width⟩ else pure a
    if event.hasErrorCode then .injected ⟨kind, event.vector, event.errorCode, .benign⟩ else plain
    if event.namesTrap then g.asInstruction (softwareInterrupt (software .trap))
    let a ← ask .readApic
    let a ← look ⟨.read, .supervisor (!(← anyBool)), fetch.width⟩
    let code ← Delivery.errorCode (.exception (if marked then full else e.withExternal false))
    let count ← usual (if during.event.isSome && !strict then 0#64 else 15#64) 15#64
    let full := if real then e.withExternal (during.event.any (·.1.setsExt)) else e
    let inherited ← anyBoolIf (← startRegs).delivering.isSome
    let marked := odd || inherited || (← regs).delivering.all (· == .benign)
    let odd ← shows .svmReportsFree
    let real := (← regs).inRealMode
    let strict ← shows .exitFetchesCode
    match ← attempt (translateCode strict offset) with
    match ← g.takeInterrupt with
    otherwise
    pure (code.filter fun _ => !odd || (!real && e.vector != VectorOf.invalidTss))
    pure (some g.vmcb.vIntrVector)
    reportInterceptedDebug e
    resume (.ofStop stopped)
    Sem Unit := do
    some (how ++ (← orZero x.errorCode 0#64).zext 32), none, []⟩ during
    startEvent { g with vmcb := (g.vmcb.setFlag vNmi false).setFlag vNmiMask true }
    startEvent { g with vmcb := g.vmcb.setFlag vIrq false }
    stuckUnless (!g.vmcb.intercepts SvmExit.busLock || during.event.isNone ||
    stuckUnless ((← cpu).has .nrips)
    stuckUnless (f.cause != .apicPage)
    virtualNmi none
    when ((← regs).diverts a .init) (maybe g.abandon)
    when (f.cause == .logFull) do
    when (g.vmcb.intercepts SvmExit.ferrFreeze && (← regs).rip == (← startRegs).rip)
    when (g.vmcb.intercepts SvmExit.init) (exitFor SvmExit.init)
    when (g.vmcb.intercepts SvmExit.taskSwitch) (g.onTaskSwitch during x)
    whenShown .exitSetsRf setResumeFlag
    whenShownIf .wideV86Code (r.mode == .wideV86) (stuck .system)
    | .inl _ | .inr (.pageFault _) => pure []
    | .inr (.ok a) => do pure ((← load 8 [a]) :: (← codeBytes strict (offset + 1#64) left))
    | .inr (.pageFault (.nested f)) => do
    | .inr .unmodelled => do
    | none => resume (.ofStop stopped)
    | some vector => Delivery.run (.external vector)
  clearResumeFlag
  Delivery.run (.injected ⟨.exception, vector, event.errorCode, .ofVector vector.toNat⟩)
  Delivery.run (.injected ⟨.nmi, VectorOf.nmi, code, .benign⟩)
  else do
  else do
  else if g.interruptDue r then do
  else if g.nmiDue r then do
  else pure address
  execInt e
  g.exit ⟨code, some error, some address, none, ← faultingCode during acc⟩ during
  g.exit ⟨SvmExit.taskSwitch, some (x.target.toBits.zext 64),
  g.host.restoreSpeculation
  g.yieldToInit e
  gpIf (!event.valid)
  if acc.isFetch || !(← cpu).has .decodeAssists then pure [] else do
  if avic then do
  if g.owesEvent then g.inject
  if strict then look fetch else do
  if ← Delivery.losesTag address then do pure (address.splice 57 (← anyBits 7))
  keepInterruptShadow during
  leaveSpace none
  let avic := g.vmcb.flag avicEnable
  let c ← cpu
  let code := SvmExit.exception e.vector
  let coded := fun kind plain =>
  let event := g.vmcb.injected
  let fetch ← programAccess .execute
  let frame ← Delivery.savedFrame (.exception e) (← regs).cs.selector
  let how := Bits.ofFlags 32
  let la ← linearAddress .cs offset 1 .execute
  let look := fun acc => ask (.translate (fetch.width.wrap la) acc)
  let masks := event.isOneOf [.nmi] && g.vmcb.flag vNmiEnable
  let next := g.vmcb.word (if (← cpu).has .nrips then nextRip else Save.rip)
  let old := (← regs).debug.debugCtl
  let r ← regs
  let rf := x.leaving.systemFlags.rf
  let software := fun kind => coded .software (.software kind event.vector)
  let status := (← regs).debug.dr6
  let vector := event.vector
  match e with
  match event.kind with
  modifyRegs frame.interrupted
  modifyRegs fun r => { r with rip := next, interruptShadow := .none }
  modifyRegs fun r => { r.afterInit c with nmiBlocked := true }
  notifyHost (.delivering e (← regs).rip)
  persist fun r => { r with debug.dr6 := status }
  persist fun r => { r with interruptShadow := .none }
  persist Regs.beforeEvent
  persistMode (.svmGuest g)
  reportDebug (.exception e)
  reportDebug .int1
  resume .halted
  startEvent { g with owesEvent := false
  watchingAccesses .debugTrapsInexact m
  when (e.exceptionClass != .benign) mayRegainShadow
  when (g.vmcb.intercepts SvmExit.shutdown) do
  when (g.vmcb.intercepts SvmExit.vintr) (unlessShownIf .avicFree avic (exitFor SvmExit.vintr))
  when (vector != VectorOf.debug && vector != VectorOf.machineCheck) setResumeFlag
  when (vector == VectorOf.debug) reportInjectedDebug
  when (vector == VectorOf.invalidTss) (unlessShown .svmEffectsFree clearResumeFlag)
  when g.vmcb.nests (modifyRegs fun r => { r with pat := g.host.word Save.pat })
  whenShown .exitSetsRf (setRflags frame.rflags)
  whenShownIf .debugExitKeepsControls ((← regs).debug.debugCtl.toBits != old.toBits)
  whenShownIf .taskExitSetsRf rf setResumeFlag
  | .debug .singleStep => when (!g.vmcb.intercepts SvmExit.init) do
  | .doorbell => do
  | .doubleFault => pure none
  | .external => Delivery.run (coded .exception (.external event.vector))
  | .hardwareException =>
  | .init => do
  | .nmi => exitFor SvmExit.nmi
  | .nmi => virtualNmi event.errorCode
  | .pageFault _ acc (.nested f) => do
  | .pageFault address acc cause => when (g.vmcb.intercepts code) do
  | .reserved | .privilegedException | .softwareException | .other => stuck .system
  | .rmw .lock loc _ =>
  | .softwareInterrupt => do
  | .succ left => do
  | .virt (.notify (.exit (.svm x))) => g.exit x during
  | .virt (.notify (.taskSwitch x)) =>
  | .waiting _ => do
  | .zero => pure []
  | _ => exitFor SvmExit.intr
  | _ => pure ()
  | _ => pure ()
  | _ => pure ()
  | _ => when (g.vmcb.intercepts code) do
  | e => do
-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-! Events in an SVM guest. APM 2 15.8.4, 15.12 to 15.14, 15.20 and 15.21. -/
/-- A fault that would have escalated is usually not marked as external, unless an earlier event
/-- A wait before the instruction pointer has moved is for an x87 error. -/
/-- An event that exits stays pending for the host. -/
/-- An INIT that the host lets through may come before a single-step trap. APM 2 8.5. -/
/-- An instruction that faults after it has saved its progress may still be in the shadow. -/
/-- APM 2 15.14.1; the flags are bits 36, 38, 44 and 48 of EXITINFO2. -/
/-- AVIC usually honours the intercept. -/
/-- Deliver what VMRUN owes: the injected event or, if there is none, #GP. Interrupts push an error
/-- DR6 stays as the host set it (APM 2 15.12.2 and D.1). The controls change as for INT1. -/
/-- End guest mode in a state that only the pending INIT can leave. -/
/-- Exceptions but #DB and #MC push RF set. #TS usually pushes it clear. -/
/-- Exit if the host takes `e`. The debug registers are written first, and CR2 is not. -/
/-- It does not block physical NMIs. -/
/-- Run `m` as an instruction that ends at the next instruction pointer, if there is one. -/
/-- Runs on the saved registers before each request. Counting the bus locks of a delivery is not
/-- Save the guest, with an event on its way. -/
/-- The delivery begins with the instruction. APM 2 15.7.3 names no exception. -/
/-- The saved address is the one that delivery would push, but usually RF is not. -/
/-- Unless `strict`, the bytes are read as data, from pages of either level. -/
/-- Up to `left` bytes of code, ending at the first fault. Uncached memory gives any bytes. -/
/-- Usually none for a fault during a delivery. Older parts may stop early (AMD erratum
1096). -/
@[expose] public section
code if asked. -/
def abandon : Sem Unit := do
def arrive (stopped : Option Stop) : Arrival → Sem Unit
def asDelivered (e : Exception) : Sem Unit := do
def asInstruction (m : Sem Unit) : Sem Unit := do
def boundary (stopped : Option Stop) (otherwise : Sem Unit) : Sem Unit := do
def codeBytes (strict : Bool) (offset : Bits 64) : (left : Nat) → Sem (List Byte)
def exitFor (code : Nat) : Sem Unit := vmExit (.svm (.plain code))
def faultingCode (during : ExitContext) (acc : Access) : Sem (List Byte) := do
def guestInt (e : Interrupt) : Sem Unit := do
def inject : Sem Unit := do
def injectException (event : EventWord) : Sem Unit := do
def mayRegainShadow : Sem Unit := do when (← leftShadow) (maybe regainShadow)
def onException (during : ExitContext) (e : Exception) : Sem Unit := do
def onRequest (during : ExitContext) : Req → Sem Unit
def onShutdown (during : ExitContext) : Sem Unit := do
def onStop (during : ExitContext) : Stop → Sem Unit
def onTaskSwitch (during : ExitContext) (x : TaskRequest) : Sem Unit := do
def pagingExit (during : ExitContext) (acc : Access) (code : Nat) (error address : Bits 64) :
def reportedError (during : ExitContext) : Exception → Sem (Option (Bits 64))
def reportInjectedDebug : Sem Unit := do
def reportInterceptedDebug (e : Exception) : Sem Unit := do
def startEvent : Sem Unit := do
def takeInterrupt : Sem (Option (Bits 8)) := do
def translateCode (strict : Bool) (offset : Bits 64) : Sem Translation := do
def virtualNmi (code : Option (Bits 32)) : Sem Unit :=
def withoutTag (address : Bits 64) : Sem (Bits 64) := do
def yieldToInit : Exception → Sem Unit
end SvmGuest
end X86
led to it. #TS and real mode usually report a code too. -/
modelled. -/
module
namespace SvmGuest
namespace X86
open Insn Sem
open Virt Vmcb
public import X86.Delivery.Startup
public import X86.Insn.System.KernelEntry
public import X86.Virt.Svm.Avic
public import X86.Virt.Svm.Exit
variable (g : SvmGuest)
