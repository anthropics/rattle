-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
module

public import X86.Sem.Access

/-! Breakpoints. One on code faults before the instruction. One on memory or a port usually traps
after an access to its bytes; the manuals also let it be lost, or match other accesses nearby.
SDM 3B 20.3.1, APM 2 13.1.3 and 13.1.7. -/

@[expose] public section
namespace X86
open Sem

namespace Sem

structure Breakpoint where
  index : Nat
  address : Bits 64
  /-- Address bits left out of the comparison. -/
  ignored : Bits 64

def Breakpoint.covers (b : Breakpoint) (la : Bits 64) : Bool :=
  (la ^^^ b.address) &&& ~~~b.ignored == 0#64

/-- On the page of a byte within 64 of `la`, as unselected lanes of a vector may match too. -/
def Breakpoint.near (b : Breakpoint) (la : Bits 64) : Bool :=
  [la - 64#64, la + 64#64].any { b with ignored := b.ignored ||| 0xFFF#64 }.covers

/-- How many low bits of its mask a breakpoint uses. -/
def maskBits (c : CpuModel) (i : Nat) : BreakpointKind → Nat
  | .code => if c.has .wideBreakpointMasks then 32 else 12
  | .memory => if c.has .wideBreakpointMasks || i == 0 then 32 else 0
  | _ => 0

/-- AMD's address tags are not compared. APM 2 5.10.4. -/
def tagBits (r : Regs) (w : BreakpointKind) : Bits 64 :=
  if w == .memory && r.efer.uaie && r.in64BitMode then Bits.allOnes 64 <<< 57 else 0#64

/-- While any breakpoint is enabled, the others may be compared and reported too. -/
def comparedSlots : Sem Debug := do
  let d := (← regs).debug
  let all ← showsIf .disabledSlotsReported (d.dr7.enables != 0#8)
  pure (if all then { d with dr7.enables := Bits.allOnes 8 } else d)

def breakpoints (w : BreakpointKind) : Sem (List Breakpoint) := do
  let c ← cpu
  let d ← comparedSlots
  let tag := tagBits (← regs) w
  let split ← quirkIf .longBreakpointSplit
    (!(← regs).efer.lma && (d.watching w).any (d.dr7.length · == 8))
  pure ((d.watching w).map fun i =>
    let low := if split && d.dr7.length i == 8 then 2 else d.dr7.length i - 1
    let mask := Bits.zext 64 (Bits.zext (maskBits c i w) (d.mask.get (Bits.ofNat 2 i)))
    ⟨i, d.address.get (Bits.ofNat 2 i), tag ||| mask ||| Bits.ofNat 64 low⟩)

def hitsAt (bs : List Breakpoint) (addresses : List (Bits 64)) : Bits 4 :=
  Bits.ofFlags 4 (bs.map fun b => (b.index, addresses.any b.covers))

/-- The breakpoints on each kind of access. -/
structure ActiveBreakpoints where
  (stores loads ports : List Breakpoint)

def activeBreakpoints : Sem ActiveBreakpoints := do
  let dr7 := (← regs).debug.dr7
  let memory ← breakpoints .memory
  pure ⟨memory, memory.filter fun b => dr7.watchesReads b.index, ← breakpoints .port⟩

/-- The translations so far, the breakpoints that matched, and whether any might have. -/
structure AccessLog where
  translated : List (Bits 64 × PAddr)
  hits : Bits 4
  near : Bool

/-- Each byte is compared at every address that was translated to its page. -/
def AccessLog.access (w : AccessLog) (bs : List Breakpoint) (loc : Loc) : AccessLog :=
  let linear := w.translated.flatMap fun x =>
    (loc.filter fun a => a / pageBytes == x.2 / pageBytes).map fun a =>
      x.1.splice 0 (Bits.ofNat 12 a)
  { w with hits := w.hits ||| hitsAt bs linear }

/-- Two linear pages were translated to one physical page. -/
def AccessLog.aliased (w : AccessLog) : Bool :=
  w.translated.any fun x => w.translated.any fun y =>
    x.2 / pageBytes == y.2 / pageBytes && x.1 >>> 12 != y.1 >>> 12

def AccessLog.usePort (w : AccessLog) (bs : List Breakpoint) (p : Port) : AccessLog :=
  let numbers := (List.range' p.number.toNat (p.width.size.bits / 8)).map (Bits.ofNat 64)
  { w with hits := w.hits ||| hitsAt bs numbers, near := w.near || !bs.isEmpty }

def AccessLog.after (w : AccessLog) (x : ActiveBreakpoints) : (q : Req) → q.Ans → AccessLog
  | .translate la _, .ok a =>
    { w with translated := (la, a) :: w.translated, near := w.near || x.stores.any (·.near la) }
  | .load loc, _ => w.access x.loads loc
  | .rmw _ loc _, _ => w.access x.stores loc
  | .store _ bytes, _ => w.access x.stores bytes.loc
  | .platform (.portIn p), _ | .platform (.portOut p _), _ => w.usePort x.ports p
  | .any _, _ | .choice _, _ | .translate _ _, _ | .fetch _, _ | .fence _, _ | .persist _, _
  | .changeTlb _, _ | .readApic, _ | .writeApic _, _ | .platform _, _ => w
  | .translatePhysical _ _, _ | .virt _, _ => w

/-- The answer to `d` that puts the trap for finished parts before a later fault. A repeated
instruction decides at its start. SDM 2 and APM 4 VPGATHERDD, SDM 3B 20.3.1.2. -/
def AccessLog.trapFirst (w : AccessLog) : (d : Choice) → Option Bool
  | .gatherDefersFault => if w.hits == 0#4 then none else some true
  | .repProbesTarget => if w.hits == 0#4 then none else some false
  | .repOutlivesCode => some false
  | _ => none

def AccessLog.shows (w : AccessLog) (d : Choice) : Prog Bool :=
  match w.trapFirst d with
  | some b => (Prog.shows .debugTrapsInexact).bind fun free => if free then .shows d else .ret b
  | none => .shows d

end Sem

def Prog.watching {α : Type} (x : ActiveBreakpoints) (w : AccessLog) :
    Prog α → Prog (α × AccessLog)
  | .ret a => .ret (a, w)
  | .exit e => .exit e
  | .ask (.choice d) k => (w.shows d).bind fun a => watching x w (k a)
  | .ask q k => .ask q fun a => watching x (w.after x q a) (k a)

namespace Sem

/-! ## Noting hits -/

def setDue (due : PendingBreakpoint) (r : Regs) : Regs := { r with breakpointDue := due }

/-- Clear the pending breakpoint and bus-lock traps. If `b`, a breakpoint trap may still follow. -/
def resetDue (b : Bool) (r : Regs) : Regs :=
  { r with breakpointDue := if b then .perhaps else .no, busLockDue := false }

/-- Code breakpoints with a length, and port breakpoints while CR4.DE is clear, need not match. -/
def dropUndefined (hits : Bits 4) : Sem (Bits 4) := do
  let r ← regs
  let long := (r.debug.watching .code).filter fun i => r.debug.dr7.length i != 1
  let ports := if r.cr4.de then [] else r.debug.watching .port
  whenShownIf .longCodeBreakpoint (!long.isEmpty) (stuck .system)
  whenShownIf .disabledPortBreakpoint (!ports.isEmpty) (stuck .system)
  let doubtful := hits &&& Bits.ofFlags 4 ((long ++ ports).map fun i => (i, true))
  if doubtful == 0#4 then pure hits else do pure (hits &&& ~~~(doubtful &&& (← anyBits 4)))

/-- A trap is due for the hits, or under `doubt` perhaps due. -/
def noteHits (doubt : Choice) (found : Bits 4) : Sem Unit := do
  let due := (← regs).breakpointDue
  let hits := due.hits ||| (← dropUndefined found)
