




















    (maybe (writeApic (·.admit (vector v) t)))
    (post (.fixed (vector v) (← trigger v)) (.one chosen))
    else .one (target v)
    else if logical v then .cluster (target v)
    if target v == Bits.allOnes 32 then .all
    maybe (post (.fixed (vector v) t) dest)
    maybe (post s (.one own))
    maybe gp
    report .sentIllegal
    when (shorthand v == .allIncludingSelf) (maybe (post s (.allBut own)))
  deriving DecidableEq
  else anyBool
  else do
  else do when (← oddLevel v) (sendAs v (.of v))
  else if DeliveryMode.of v == .init then whenShown .initLowered (sendAs v .init)
  else sendFixed (toSelf (Bits.zext 64 x))
  if !broadcast && [.fixed, .nmi].contains (DeliveryMode.of v) then showsBare .apicCornersFree
  if !levelTriggered v || asserts v then sendAs v (.of v)
  if enabled && legalVector x then writeApic (·.request x .edge)
  if legalVector (vector v) then post (.fixed (vector v) t) dest else do
  if levelTriggered v then do pure (if ← oddLevel v then .level else .edge) else pure .edge
  if shorthand v == .none || shorthand v == .allExcludingSelf then post s (destination own v)
  let broadcast := toAll v || target v == Bits.allOnes 32
  let chosen ← anyBits 32
  let dest := destination own v
  let enabled := (← ask .readApic).enabled
  let first := if amd then 0x2000000#32 else if logical v then 0x7FF0000#32 else 0x7FFF#32
  let own := (← cpu).apicId
  let own := (← cpu).apicId
  let t ← trigger v
  match shorthand v with
  match toAll v, v.bit 18 with
  maybe gp
  shorthand v == .none && target v != Bits.allOnes 32 && !Bits.ult (target v) first
  stuckIf (wideTarget (← quirk .amdApic) v)
  when (!(← quirk .amdApic)) (maybe (report .lowestRefused))
  when (!enabled) do gpIf (← showsBare .apicCornersFree)
  when (!legalVector (vector v)) (maybe (report .sentIllegal))
  when (dest.includes own && !(← ask .readApic).enabled)
  when (shorthand v == .allExcludingSelf || (destination (← cpu).apicId v).includes chosen)
  | .allExcludingSelf => .allBut own
  | .allIncludingSelf => .all
  | .fixed => sendFixed v
  | .init => if vector v == 0#8 then sendSpecial v .init else stuck .system
  | .lowest => sendToLowest v
  | .nmi => sendSpecial v (.nmi (vector v))
  | .none =>
  | .self => .one own
  | .sipi => unlessShown .startupUnordered (sendSpecial v (.sipi (vector v)))
  | .smi | .reserved | .extInt => stuck .system
  | false, false => .none
  | false, true => .self
  | true, false => .allIncludingSelf
  | true, true => .allExcludingSelf
-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-! Sending interrupts. A command holds a vector, a delivery mode and a destination.
/-- A command to lower a level may send nothing. -/
/-- A disabled controller may still take its own interrupt. An illegal vector may stay unsent. -/
/-- A level-triggered command usually acts as an edge, or sends nothing if it lowers the level.
/-- A mode that x2APIC reserves. At most one destination is reached; after a broadcast it may be
/-- A request for level triggering is followed or, as Intel documents, ignored. -/
/-- Chips compare only the low bits of a target: at least 25 on AMD, and on Intel 15, or 11 of a
/-- The request is recorded at once. SDM 3A 13.12.11, APM 2 16.15. A disabled controller may
/-- The short forms that include the sender are valid only for ordinary interrupts. -/
/-- The vector of INIT must be zero. A startup signal may be lost. -/
@[expose] public section
Broadcasts and rarer modes may differ. -/
cluster's number. Intel reserves the largest ID, so it and its cluster count as wide too.
def asserts (v : Bits 64) : Bool := v.bit 14
def destination (own : Bits 32) (v : Bits 64) : Destination :=
def levelTriggered (v : Bits 64) : Bool := v.bit 15
def logical (v : Bits 64) : Bool := v.bit 11
def oddLevel (v : Bits 64) : Sem Bool :=
def post (s : ApicSignal) (d : Destination) : Sem Unit := askPlatform (.ipi ⟨s, d⟩)
def report (e : ApicError) : Sem Unit := writeApic (·.fail e)
def send (v : Bits 64) : Sem Unit := do
def sendAs (v : Bits 64) : DeliveryMode → Sem Unit
def sendFixed (v : Bits 64) : Sem Unit := do
def sendSpecial (v : Bits 64) (s : ApicSignal) : Sem Unit := do
def sendToLowest (v : Bits 64) : Sem Unit := do
def sendToSelf (x : Bits 8) : Sem Unit := do
def shorthand (v : Bits 64) : Shorthand :=
def target (v : Bits 64) : Bits 32 := v.slice 32 32
def toAll (v : Bits 64) : Bool := v.bit 19
def toSelf (v : Bits 64) : Bits 64 := v.setBit 18 true
def trigger (v : Bits 64) : Sem Trigger :=
def vector (v : Bits 64) : Bits 8 := v.slice 0 8
def wideTarget (amd : Bool) (v : Bits 64) : Bool :=
end Icr
end X86.Insn
inductive Shorthand | none | self | allIncludingSelf | allExcludingSelf
module
namespace Icr
namespace X86.Insn
open Sem
public import X86.Sem.Fault
public import X86.Sem.Registers
refuse it. -/
SDM 3A 13.12.1.3 and 13.12.10.1. -/
SDM 3A 13.5.3, 13.6.1 and 13.12.9, APM 2 16.5 and 16.13. -/
the sender. -/
