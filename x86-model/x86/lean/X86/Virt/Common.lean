


























    Bits.zext 32 (Bits.ofNat 3 kind.number ++ e.vector)
    readsFirst := none, next := none, apicWrite := none }
  (began activity : ActivityState)
  (lockedBus userInterrupt : Bool)
  /-- The end of the instruction that faults. -/
  /-- The event being delivered, and where it would return. -/
  /-- Whether the instruction reads the operand that it was refused to write. -/
  apicWrite : Option Nat
  ask (.virt (.notify (.exit x)))
  commit
  deriving DecidableEq
  event : Option (Interrupt × Bits 64)
  let code ← if (← regs).inRealMode then pure none else Delivery.errorCode e
  let low := Bits.ofFlags 32 [(11, code.isSome), (31, true)] |||
  let word : Bits 64 := Bits.zext 32 (← orAny code) ++ low
  lift (.exit a.ending)
  next : Option (Bits 64)
  pure word
  readsFirst : Option Bool
  stuck .system
  { event := none, began := a, activity := a, lockedBus := false, userInterrupt := false
  | .active => .resume
  | .halted => .stop .halted
  | .shutdown => .stop .shutdown
  | .waitForSipi => .stop .waitForSipi
  | none => anyBits 64
  | some (.waiting _) | none => .active
  | some .halted => .halted
  | some .shutdown => .shutdown
  | some .waitForSipi => .waitForSipi
  | some x => pure x
-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-! What both vendors share: the state of a guest, the description of events, and exits. In comments
/-- A processor in MWAIT counts as active. SDM 3C 30.1. -/
/-- An event as control blocks describe it, with any error code in the upper half. -/
/-- End what the guest is doing. The saved registers are what the host sees. `supervise` replaces
/-- How a program ends that leaves the processor in this state. -/
/-- Nothing is cached any more from guests that ran before the run began. -/
/-- The change outlasts a fault. -/
/-- The states in which an entry leaves a guest, and which an exit reports. SDM 3C 27.4.2. -/
/-- The vector is that of INT3 or INTO. -/
/-- What the guest was doing when it exits. -/
@[expose] public section
abbrev EventWord := Bits 64
def ActivityState.ending : ActivityState → Exit
def ActivityState.ofStop : Option Stop → ActivityState
def errorCode : Option (Bits 32) := if w.hasErrorCode then some (w.slice 32 32) else none
def eventWord (kind : EventKind) (e : Interrupt) : Sem EventWord := do
def ExitContext.start (a : ActivityState) : ExitContext :=
def forgetPast : Sem Unit := setVirt fun v => { v with pastUnknown := false }
def hasErrorCode : Bool := w.bit 11
def isOneOf (kinds : List EventKind) : Bool := w.valid && kinds.contains w.kind
def kind : EventKind := EventKind.all.getD (w.field 8 3) .other
def marked (unblockedNmi inner : Bool) : EventWord := (w.setBit 12 unblockedNmi).setBit 13 inner
def namesTrap : Bool := [VectorOf.breakpoint, VectorOf.overflow].contains w.vector
def nestedException : Bool := w.bit 13
def orAny : Option (Bits 64) → Sem (Bits 64)
def persistMode (x : VirtMode) : Sem Unit := persistVirt fun v => { v with mode := x }
def persistVirt (f : Virt → Virt) : Sem Unit := persist fun r => { r with virt := f r.virt }
def resume (a : ActivityState) : Sem α := do
def setMode (x : VirtMode) : Sem Unit := setVirt fun v => { v with mode := x }
def setVirt (f : Virt → Virt) : Sem Unit := modifyRegs fun r => { r with virt := f r.virt }
def valid : Bool := w.bit 31
def vector : Bits 8 := w.slice 0 8
def vmExit (x : VmExit) : Sem α := do
end EventWord
end Virt
end X86
inductive ActivityState | active | halted | shutdown | waitForSipi
module
namespace EventWord
namespace Virt
namespace X86
open Sem
public import X86.Delivery.Delivery
public import X86.Machine.Guest.Route
public import X86.Msr.Msr
structure ExitContext where
the rest of the program by the exit, so a guest never reaches `stuck`. -/
under `Virt/`, "usually" says what happens when the nearby `Choice` is not shown. -/
variable (w : EventWord)
variable {α : Type}
