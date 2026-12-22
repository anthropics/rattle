



















      (·.arrive stopped x) (stuck .system)
    (pure ())
    byGuest (fun g => do vmExit (.vmx (← g.exitOnArrival (.ofStop stopped) x)))
    byGuest (·.onStop during s) (·.onStop during s) (pure ())
    let a ← answer q
    match (← regs).virt.mode with
    modifyRegs (savedAfter · q)
    modifyRegs fun _ => r
    onRequest during q
    Sem Unit := do
    stop s
    supervise (during.after q) (k a)
    whenVmx (·.onDone during)
    { during with event := some (e, returnTo), activity := .active }
    { during with lockedBus := during.lockedBus || crossesLine (loc.headD 0) loc.length }
    | .vmxGuest g => g.translate la acc
    | _ => ask (.translate la acc)
  byGuest (fun g => onFault (g.onRequest during q) (onRaise during)) (·.onRequest during q)
  byGuest (·.boundary stopped otherwise) (·.boundary stopped otherwise) otherwise
  byGuest (·.onException during e) (·.onException during e) (pure ())
  dropFaulted e
  forgetInjected
  let e ← orSpurious raised
  match (← regs).virt.mode with
  match e.escalate ((← regs).delivering.getD .benign) with
  modifyRegs e.report
  noteNestedFault e
  onException during (asRaised e)
  raise e
  supervise (.start (.ofStop stopped)) (m.run (← cpu) (← regs))
  supervised stopped m
  when (← regs).virt.injected.isSome (persistVirt fun v => { v with injected := none })
  whenVmx (·.startTimeout stopped)
  | .ask q k => do
  | .doubleFault => .alignmentCheck true
  | .exit (.raise e) => onRaise during e
  | .exit (.stop s) => do
  | .exit x => lift (.exit x)
  | .persist f => f saved
  | .ret r => do
  | .rmw _ loc _ =>
  | .svmGuest g => svm g
  | .translate la acc => do
  | .virt (.notify (.delivering e returnTo)) =>
  | .virt (.notify (.refused next b)) => { during with next := some next, readsFirst := b }
  | .virt (.notify (.writesApic offset)) => { during with apicWrite := some offset }
  | .virt (.notify .delivered) => { during with event := none }
  | .virt (.notify .lockedBus) => { during with lockedBus := true }
  | .virt (.notify .userInterrupt) => { during with userInterrupt := true }
  | .virtualNmi | .owed | .preemption => boundary stopped (stuck .system)
  | .vmxGuest g => vmx g
  | _ => during
  | _ => host
  | _ => saved
  | e => e
  | none => byGuest (·.onShutdown during) (·.onShutdown during) (pure ())
  | q => ask q
  | some .doubleFault => onException during .doubleFault
  | some _ => pure ()
  | x =>
-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-! Guest mode is a handler around the programs that a guest runs. It follows the saved registers
/-- A program raises a double fault only in place of an alignment fault that shuts the processor
/-- For work that starts between instructions, which may start the instruction time-out. -/
/-- Run the case for the kind of guest. -/
/-- Runs on the saved registers. -/
/-- The host may take the fault, or what it turns into. SDM 3C 28.2, APM 2 15.7.3. -/
/-- What a request adds to the record. -/
@[expose] public section
and the event being delivered, and replaces the rest of a program by an exit where the host takes a
def answer : (q : Req) → Sem q.Ans
def arrive (stopped : Option Stop) : Arrival → Sem Unit
def asRaised : Exception → Exception
def boundary (stopped : Option Stop) (otherwise : Sem Unit) : Sem Unit :=
def byGuest (vmx : VmxGuest → Sem Unit) (svm : SvmGuest → Sem Unit) (host : Sem Unit) :
def delivering (m : Sem Unit) : Sem Unit := byGuest (·.throughApic .other m) (fun _ => m) m
def ExitContext.after (during : ExitContext) : Req → ExitContext
def forgetInjected : Sem Unit := do
def onException (during : ExitContext) (e : Exception) : Sem Unit :=
def onRaise (during : ExitContext) (raised : Exception) : Sem Unit := do
def onRequest (during : ExitContext) (q : Req) : Sem Unit :=
def savedAfter (saved : Regs) : Req → Regs
def started (stopped : Option Stop) (m : Sem Unit) : Sem Unit := do
def supervise (during : ExitContext) : Prog Regs → Sem Unit
def supervised (stopped : Option Stop) (m : Sem Unit) : Sem Unit := do
def whenVmx (m : VmxGuest → Sem Unit) : Sem Unit := byGuest m (fun _ => pure ()) (pure ())
down. -/
end Virt
end X86
fault or a notice. Fault handlers inside the program see a refusal by the host's page tables as a
module
namespace Virt
namespace X86
open Sem
page fault, and see no other exit. -/
public import X86.Virt.Svm.Event
public import X86.Virt.Vmx.Boundary
public import X86.Virt.Vmx.Signal
