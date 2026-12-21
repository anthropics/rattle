-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
module

public import X86.Sem.Fault
public import X86.Sem.Registers

/-! Sending interrupts. A command holds a vector, a delivery mode and a destination.
SDM 3A 13.5.3, 13.6.1 and 13.12.9, APM 2 16.5 and 16.13. -/

@[expose] public section
namespace X86.Insn
open Sem

inductive Shorthand | none | self | allIncludingSelf | allExcludingSelf
  deriving DecidableEq

namespace Icr

def vector (v : Bits 64) : Bits 8 := v.slice 0 8
def logical (v : Bits 64) : Bool := v.bit 11
def asserts (v : Bits 64) : Bool := v.bit 14
def levelTriggered (v : Bits 64) : Bool := v.bit 15
def toAll (v : Bits 64) : Bool := v.bit 19
def target (v : Bits 64) : Bits 32 := v.slice 32 32

def shorthand (v : Bits 64) : Shorthand :=
  match toAll v, v.bit 18 with
  | false, false => .none
  | false, true => .self
  | true, false => .allIncludingSelf
  | true, true => .allExcludingSelf

def destination (own : Bits 32) (v : Bits 64) : Destination :=
  match shorthand v with
  | .none =>
    if target v == Bits.allOnes 32 then .all
    else if logical v then .cluster (target v)
    else .one (target v)
  | .self => .one own
  | .allIncludingSelf => .all
  | .allExcludingSelf => .allBut own

def toSelf (v : Bits 64) : Bits 64 := v.setBit 18 true

def post (s : ApicSignal) (d : Destination) : Sem Unit := askPlatform (.ipi ⟨s, d⟩)

def report (e : ApicError) : Sem Unit := writeApic (·.fail e)

/-- A level-triggered command usually acts as an edge, or sends nothing if it lowers the level.
Broadcasts and rarer modes may differ. -/
def oddLevel (v : Bits 64) : Sem Bool :=
  let broadcast := toAll v || target v == Bits.allOnes 32
  if !broadcast && [.fixed, .nmi].contains (DeliveryMode.of v) then showsBare .apicCornersFree
  else anyBool

/-- A request for level triggering is followed or, as Intel documents, ignored. -/
def trigger (v : Bits 64) : Sem Trigger :=
  if levelTriggered v then do pure (if ← oddLevel v then .level else .edge) else pure .edge

/-- A disabled controller may still take its own interrupt. An illegal vector may stay unsent. -/
def sendFixed (v : Bits 64) : Sem Unit := do
