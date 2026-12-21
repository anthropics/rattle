-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
module

public import X86.Virt.Svm.Event
public import X86.Virt.Vmx.Boundary
public import X86.Virt.Vmx.Signal

/-! Guest mode is a handler around the programs that a guest runs. It follows the saved registers
and the event being delivered, and replaces the rest of a program by an exit where the host takes a
fault or a notice. Fault handlers inside the program see a refusal by the host's page tables as a
page fault, and see no other exit. -/

@[expose] public section
namespace X86
open Sem
namespace Virt

/-- Run the case for the kind of guest. -/
def byGuest (vmx : VmxGuest → Sem Unit) (svm : SvmGuest → Sem Unit) (host : Sem Unit) :
    Sem Unit := do
  match (← regs).virt.mode with
  | .vmxGuest g => vmx g
  | .svmGuest g => svm g
  | _ => host

def whenVmx (m : VmxGuest → Sem Unit) : Sem Unit := byGuest m (fun _ => pure ()) (pure ())

def onException (during : ExitContext) (e : Exception) : Sem Unit :=
  byGuest (·.onException during e) (·.onException during e) (pure ())

/-- A program raises a double fault only in place of an alignment fault that shuts the processor
down. -/
def asRaised : Exception → Exception
  | .doubleFault => .alignmentCheck true
  | e => e

/-- The host may take the fault, or what it turns into. SDM 3C 28.2, APM 2 15.7.3. -/
def onRaise (during : ExitContext) (raised : Exception) : Sem Unit := do
  let e ← orSpurious raised
  noteNestedFault e
  dropFaulted e
  onException during (asRaised e)
  modifyRegs e.report
  match e.escalate ((← regs).delivering.getD .benign) with
  | some .doubleFault => onException during .doubleFault
  | some _ => pure ()
  | none => byGuest (·.onShutdown during) (·.onShutdown during) (pure ())
  raise e

def onRequest (during : ExitContext) (q : Req) : Sem Unit :=
  byGuest (fun g => onFault (g.onRequest during q) (onRaise during)) (·.onRequest during q)
    (pure ())

def answer : (q : Req) → Sem q.Ans
  | .translate la acc => do
    match (← regs).virt.mode with
    | .vmxGuest g => g.translate la acc
    | _ => ask (.translate la acc)
  | q => ask q
