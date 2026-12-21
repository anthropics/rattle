-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
module

public import X86.Delivery.Delivery
public import X86.Msr.Msr
public import X86.Machine.Guest.Route

/-! What both vendors share: the state of a guest, the description of events, and exits. In comments
under `Virt/`, "usually" says what happens when the nearby `Choice` is not shown. -/

@[expose] public section
namespace X86
open Sem

/-- The states in which an entry leaves a guest, and which an exit reports. SDM 3C 27.4.2. -/
inductive ActivityState | active | halted | shutdown | waitForSipi
  deriving DecidableEq

/-- A processor in MWAIT counts as active. SDM 3C 30.1. -/
def ActivityState.ofStop : Option Stop → ActivityState
  | some .halted => .halted
  | some .shutdown => .shutdown
  | some .waitForSipi => .waitForSipi
  | some (.waiting _) | none => .active

/-- How a program ends that leaves the processor in this state. -/
def ActivityState.ending : ActivityState → Exit
  | .active => .resume
  | .halted => .stop .halted
  | .shutdown => .stop .shutdown
  | .waitForSipi => .stop .waitForSipi

/-- An event as control blocks describe it, with any error code in the upper half. -/
abbrev EventWord := Bits 64

namespace EventWord
variable (w : EventWord)

def vector : Bits 8 := w.slice 0 8
def hasErrorCode : Bool := w.bit 11
def nestedException : Bool := w.bit 13
def valid : Bool := w.bit 31
def errorCode : Option (Bits 32) := if w.hasErrorCode then some (w.slice 32 32) else none

def kind : EventKind := EventKind.all.getD (w.field 8 3) .other

def isOneOf (kinds : List EventKind) : Bool := w.valid && kinds.contains w.kind

/-- The vector is that of INT3 or INTO. -/
def namesTrap : Bool := [VectorOf.breakpoint, VectorOf.overflow].contains w.vector

def marked (unblockedNmi inner : Bool) : EventWord := (w.setBit 12 unblockedNmi).setBit 13 inner

end EventWord
