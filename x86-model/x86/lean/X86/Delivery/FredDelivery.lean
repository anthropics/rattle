





















      interruptShadow := if delayed then .sti else .none, delivering := some e.exceptionClass }
     ← gpr .rsp, info ++ frame.ss.toBits, data, 0#64]
    (pure ())
    [(← Delivery.errorCode e).getD 0#64, frame.rip, kernelInfo r ++ frame.cs.toBits, frame.rflags,
    Bits.ofFlags 16 [(0, delayed), (1, isCall e), (2, e.kind == .nmi)])
    let ssp := (← regs).fredSsp level
    setSegment .ss (.flatData ((← regs).cs.selector.plus 1#13) ring0)
    setSsp ssp
    swapGs
    when (ssp.bit 2) do raise (.generalProtection ⟨.none, e.setsExt && (← anyBool)⟩)
    { s with
    || r.virt.injected.any (·.nestedException)
  (own.lookup level).getD (r.cet.plSsp.get ring0)
  Bits.zext 64 d.hits ||| Bits.ofFlags 64 [(11, busLock), (13, d.bd), (14, d.bs)]
  Delivery.writeWords (pure .implicit) (raise (.stackFault code)) top
  else anyBool
  else Bits.zext 48 (Bits.ofBool 1 r.awaitsEndbranch ++ r.fred.config.level)
  else if (e.kind == .hardwareException && !nested) || (← regs).virt.injected.isSome then pure true
  else if Bits.ult r.fred.config.level level then some level
  else if e.isNmi then usually .fredDropsStiDelay true
  else none
  else onFault (pushShadowFrame old (kernelInfo old) false) fun e => raise (e.withExternal external)
  if (← startRegs).interruptShadow != .sti then pure false
  if old.inUserMode then saveUserSsp old
  if r.inUserMode then 0#48
  if r.inUserMode then some (if nested || e.isDoubleFault then level else 0#2)
  let code := e.faultCode .none
  let d := cause.record (.ofBits 0#64) hits
  let data := (r.virt.injected.map (·.data)).getD (← eventData e)
  let delayed ← followsSti e nested
  let entry := r.fred.config.handlerPage ++ (if r.inUserMode then 0#12 else 0x100#12)
  let frame ← Delivery.savedFrame e r.cs.selector
  let hits := (← currentHits start cause) &&& (← regs).debug.dr6.hits
  let info ← eventInfo e nested delayed
  let length := Bits.zext 4 (r.rip - (← startRegs).rip)
  let level := r.fred.eventLevel e
  let nested := ((← startRegs).delivering.isSome && !e.isNmi)
  let origin := Bits.ofFlags 8 [(5, r.in64BitMode), (6, marksNestedException r e nested)]
  let own := [(1#2, r.fred.ssp1), (2#2, r.fred.ssp2), (3#2, r.fred.ssp3)]
  let r ← regs
  let r ← regs
  let stack := newStack r e nested
  let start ← startRegs
  let top := stackTop r stack - 64#64
  modifyRegs (resetDue false)
  modifyRegs (setFred (·.atLevel level))
  modifyRegs fun r => { r with rip := rip, interruptShadow := .none, delivering := none }
  nested && (!e.isDoubleFault || r.virt.injected.isSome)
  persist fun s =>
  pure (cause.alone hits start.busLockDue)
  pure (length ++ origin ++ Bits.ofNat 4 e.kind.number ++ Bits.zext 16 e.vector ++
  raiseIf (!Segmentation.canonical r entry) (.generalProtection code)
  setGpr .rsp rsp
  setRflags 0#64
  setTracker .idle
  startHandler entry top (stack.getD r.fred.config.level)
  stuckUnless (← quirk .fredDocumented)
  when (← regs).shadowActive (switchShadow e stack)
  when r.inUserMode (setCode (.flatCode64 r.star.kernel ring0) ring0)
  when r.inUserMode do
  when r.shadowActive (saveShadow (frame.interrupted r) code.external)
  | .exception (.debug cause) => debugData cause
  | .exception (.pageFault address _ _) => pure address
  | .exception (.xfd components) => pure components
  | .external _ => f.config.interruptLevel
  | .nmi sources => do return if (← cpu).has .nmiSource then Bits.zext 64 sources else 0#64
  | .software .interrupt _ | .software .systemCall _ => true
  | _ => false
  | _ => pure 0#64
  | e => if isCall e then 0#2 else f.stklvls.lane 2 e.vector.toNat
  | none => (r.gpr.get .rsp - Bits.zext 64 (r.fred.config.skippedLines ++ 0#6)) &&& ~~~63#64
  | none => do when (← regs).fred.config.skipsSlot (addSsp (-8#64))
  | some level => do
  | some level => r.fred.rsp.get level
-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-! Delivery with CR4.FRED set. Every event goes to one of two entry points, for user and for
/-- Events in user code enter at the start of the handler page, others 256 bytes in. -/
/-- Pending debug traps are dropped. -/
/-- SDM 3A 8.3.4 and 8.3.5 give different error codes for a misaligned shadow stack. -/
/-- The bits of DR6 for `cause` alone. -/
/-- The bits saved above CS. -/
/-- The bits saved above SS. The length is zero unless an instruction asked for the event. -/
/-- The level of the stack to switch to, if any. -/
/-- The new stack's pointer, or the current one less `skippedLines` and aligned down to 64. -/
/-- Whether the frame records the delay after STI. SDM 3A 8.3.2.1 and 8.3.5 agree only on
@[expose] public section
def DebugCause.alone (cause : DebugCause) (hits : Bits 4) (busLock : Bool) : Bits 64 :=
def debugData (cause : DebugCause) : Sem (Bits 64) := do
def enter (e : Interrupt) : Sem Unit := do
def eventData : Interrupt → Sem (Bits 64)
def eventInfo (e : Interrupt) (nested delayed : Bool) : Sem (Bits 48) := do
def eventLevel (f : Fred) : Interrupt → StackLevel
def followsSti (e : Interrupt) (nested : Bool) : Sem Bool := do
def isCall : Interrupt → Bool
def kernelInfo (r : Regs) : Bits 48 :=
def marksNestedException (r : Regs) (e : Interrupt) (nested : Bool) : Bool :=
def newStack (r : Regs) (e : Interrupt) (nested : Bool) : Option StackLevel :=
def Regs.fredSsp (r : Regs) (level : StackLevel) : Bits 64 :=
def saveShadow (old : Regs) (external : Bool) : Sem Unit :=
def Sem.setFred (f : Fred → Fred) (r : Regs) : Regs := { r with fred := f r.fred }
def stackTop (r : Regs) : Option StackLevel → Bits 64
def startHandler (rip rsp : Bits 64) (level : StackLevel) : Sem Unit := do
def switchShadow (e : Interrupt) : Option StackLevel → Sem Unit
end Fred
end X86
hardware exceptions. -/
kernel code, and the frame says which event it was. SDM 3A 8.3. -/
module
namespace Fred
namespace X86
open Sem
public import X86.Delivery.Gate
public import X86.Sem.Breakpoint
