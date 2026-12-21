-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
module

public import X86.Insn.System.KernelEntry
public import X86.Delivery.Startup
public import X86.Virt.Svm.Avic
public import X86.Virt.Svm.Exit

/-! Events in an SVM guest. APM 2 15.8.4, 15.12 to 15.14, 15.20 and 15.21. -/

@[expose] public section
namespace X86
open Insn Sem
namespace SvmGuest
open Virt Vmcb
variable (g : SvmGuest)

/-- Save the guest, with an event on its way. -/
def startEvent : Sem Unit := do
  persistMode (.svmGuest g)
  persist Regs.beforeEvent

/-- Unless `strict`, the bytes are read as data, from pages of either level. -/
def translateCode (strict : Bool) (offset : Bits 64) : Sem Translation := do
  let la ← linearAddress .cs offset 1 .execute
  let fetch ← programAccess .execute
  let look := fun acc => ask (.translate (fetch.width.wrap la) acc)
  if strict then look fetch else do
    let a ← look ⟨.read, .supervisor (!(← anyBool)), fetch.width⟩
    if a.isPageFault then look ⟨.read, .user, fetch.width⟩ else pure a

/-- Up to `left` bytes of code, ending at the first fault. Uncached memory gives any bytes. -/
def codeBytes (strict : Bool) (offset : Bits 64) : (left : Nat) → Sem (List Byte)
  | .zero => pure []
  | .succ left => do
    match ← attempt (translateCode strict offset) with
    | .inr (.pageFault (.nested f)) => do
      stuckUnless (f.cause != .apicPage && f.cause != .misplaced)
      pure []
    | .inl _ | .inr (.pageFault _) => pure []
    | .inr .unmodelled => do
      let noise ← anyBits 120
      pure (noise.toBytes.take (← anyUpTo (left + 1)))
    | .inr (.ok a) => do pure ((← load 8 [a]) :: (← codeBytes strict (offset + 1#64) left))

/-- Usually none for a fault during a delivery. Older parts may stop early (AMD erratum
1096). -/
def faultingCode (during : ExitContext) (acc : Access) : Sem (List Byte) := do
  if acc.isFetch || !(← cpu).has .decodeAssists then pure [] else do
    let strict ← shows .exitFetchesCode
    let count ← usual (if during.event.isSome && !strict then 0#64 else 15#64) 15#64
    codeBytes strict (← regs).rip count.toNat

def pagingExit (during : ExitContext) (acc : Access) (code : Nat) (error address : Bits 64) :
    Sem Unit := do
  g.exit ⟨code, some error, some address, none, ← faultingCode during acc⟩ during

/-- A fault that would have escalated is usually not marked as external, unless an earlier event
led to it. #TS and real mode usually report a code too. -/
def reportedError (during : ExitContext) : Exception → Sem (Option (Bits 64))
  | .doubleFault => pure none
  | e => do
    let odd ← shows .svmReportsFree
    let inherited ← anyBoolIf (← startRegs).delivering.isSome
    let marked := odd || inherited || (← regs).delivering.all (· == .benign)
    let real := (← regs).inRealMode
    let full := if real then e.withExternal (during.event.any (·.1.setsExt)) else e
    let code ← Delivery.errorCode (.exception (if marked then full else e.withExternal false))
    pure (code.filter fun _ => !odd || (!real && e.vector != VectorOf.invalidTss))

/-- The saved address is the one that delivery would push, but usually RF is not. -/
def asDelivered (e : Exception) : Sem Unit := do
  let frame ← Delivery.savedFrame (.exception e) (← regs).cs.selector
  modifyRegs frame.interrupted
  whenShown .exitSetsRf (setRflags frame.rflags)

/-- An instruction that faults after it has saved its progress may still be in the shadow. -/
def mayRegainShadow : Sem Unit := do when (← leftShadow) (maybe regainShadow)

def withoutTag (address : Bits 64) : Sem (Bits 64) := do
  if ← Delivery.losesTag address then do pure (address.splice 57 (← anyBits 7))
  else pure address

def reportInterceptedDebug (e : Exception) : Sem Unit := do
  let old := (← regs).debug.debugCtl
  reportDebug (.exception e)
  whenShownIf .debugExitKeepsControls ((← regs).debug.debugCtl.toBits != old.toBits)
    (persist fun r => { r with debug.debugCtl := old })

/-- End guest mode in a state that only the pending INIT can leave. -/
def abandon : Sem Unit := do
  let c ← cpu
  g.host.restoreSpeculation
  when g.vmcb.nests (modifyRegs fun r => { r with pat := g.host.word Save.pat })
  modifyRegs fun r => { r.afterInit c with nmiBlocked := true }
  leaveSpace none
  resume .halted

/-- An INIT that the host lets through may come before a single-step trap. APM 2 8.5. -/
def yieldToInit : Exception → Sem Unit
  | .debug .singleStep => when (!g.vmcb.intercepts SvmExit.init) do
    let a ← ask .readApic
    when ((← regs).diverts a .init) (maybe g.abandon)
  | _ => pure ()

/-- Exit if the host takes `e`. The debug registers are written first, and CR2 is not. -/
def onException (during : ExitContext) (e : Exception) : Sem Unit := do
  let code := SvmExit.exception e.vector
  g.yieldToInit e
  keepInterruptShadow during
  when (e.exceptionClass != .benign) mayRegainShadow
  match e with
  | .pageFault _ acc (.nested f) => do
    stuckUnless (f.cause != .apicPage)
    asDelivered e
    when (f.cause == .logFull) do
      g.exit ⟨SvmExit.pmlFull, some (← anyBits 64), some (← anyBits 64), none, []⟩ during
    g.pagingExit during acc SvmExit.nestedFault (← f.errorCode (← regs).paging) (← f.reported)
  | .pageFault address acc cause => when (g.vmcb.intercepts code) do
    asDelivered e
    g.pagingExit during acc code (← Delivery.pageFaultCode acc cause) (← withoutTag address)
  | _ => when (g.vmcb.intercepts code) do
    reportInterceptedDebug e
    asDelivered e
    g.exit { SvmExit.plain code with info1 := ← reportedError during e } during

