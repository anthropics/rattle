





















































      let late ← showsIf .debugTrapsInexact (r.breakpointDue == .perhaps)
      m
      modifyRegs (resetDue r.systemFlags.rf)
      raiseIf (r.trapDue || late) (.debug .memory)
      regs
      x.1.splice 0 (Bits.ofNat 12 a)
    (!(← regs).efer.lma && (d.watching w).any (d.dr7.length · == 8))
    ((List.range bytes).map fun i => width.wrap (start + Bits.ofNat 64 i)))
    (loc.filter fun a => a / pageBytes == x.2 / pageBytes).map fun a =>
    (modifyRegs (setDue .unnamed))
    (modifyRegs fun r => setDue .unnamed (resetDue false r))
    codeBreakpoint
    if r.breakpointDue == .perhaps || r.busLockDue then .debugTrapsInexact else .trapReportFree
    let d := r.debug
    let dr6 := cause.record { old with noTransaction := outside } (← reportedHits r cause)
    let dr7 := { d.dr7 with gd := guard }
    let guard := d.dr7.gd && (← cause.mayKeep)
    let held := [← startRegs, x.1].any (·.interruptShadow == .movSs)
    let kept := if ← cause.mayKeep then d.debugCtl else d.debugCtl.afterDebugException
    let low := if split && d.dr7.length i == 8 then 2 else d.dr7.length i - 1
    let mask := Bits.zext 64 (Bits.zext (maskBits c i w) (d.mask.get (Bits.ofNat 2 i)))
    let mayWait := r.interruptShadow == .sti && (← quirk .stiHoldsTrap)
    let odd := switched || held || x.2.aliased
    let old := { d.dr6 with noBusLock := unlocked && !r.busLockDue }
    let outside := old.noTransaction || !(← cause.mayKeep)
    let r ← regs
    let switched := x.1.tr.selector.index != (← regs).tr.selector.index
    let tree ← detach do
    let unlocked ← if d.dr6.noBusLock then pure true else cause.setsBusLockBit
    let x ← lift (tree.watching all ⟨[], 0#4, false⟩)
    memoryBreakpoint
    modifyRegs (setDue .perhaps)
    modifyRegs fun _ => x.1
    persist (resetDue r.trapPending)
    persist fun s => { s with debug.dr6 := dr6, debug.dr7 := dr7, debug.debugCtl := kept }
    Prog α → Prog (α × AccessLog)
    Sem Unit := do
    when (← if mayWait then shows .heldTrapFree else pure true) do
    when x.2.near (noteHits (if odd then .debugTrapsInexact else doubt) x.2.hits)
    x.2 / pageBytes == y.2 / pageBytes && x.1 >>> 12 != y.1 >>> 12
    { w with translated := (la, a) :: w.translated, near := w.near || x.stores.any (·.near la) }
    ⟨i, d.address.get (Bits.ofNat 2 i), tag ||| mask ||| Bits.ofNat 64 low⟩)
  (la ^^^ b.address) &&& ~~~b.ignored == 0#64
  (stores loads ports : List Breakpoint)
  /-- Address bits left out of the comparison. -/
  [la - 64#64, la + 64#64].any { b with ignored := b.ignored ||| 0xFFF#64 }.covers
  address : Bits 64
  Bits.ofFlags 4 (bs.map fun b => (b.index, addresses.any b.covers))
  commit
  dropUndefined (hitsAt (← breakpoints .code) [Segmentation.instructionStart r])
  else cause.heldHits r
  else do
  else do pure (if ← quirk .faultNamesHeldHits then hits else 0#4)
  else if ← cause.reportsCode r then do pure ((← cause.heldHits r) ||| (← codeHits))
  else when (hits != 0#4) (modifyRegs (setDue (.matched hits)))
  hits : Bits 4
  if all.stores.isEmpty && all.ports.isEmpty then m else do
  if cause.isTrap || hits == 0#4 then pure hits
  if doubtful == 0#4 then pure hits else do pure (hits &&& ~~~(doubtful &&& (← anyBits 4)))
  if r.interruptShadow == .movSs then whenShown .breakpointAfterMovSs codeBreakpoint
  if w == .memory && r.efer.uaie && r.in64BitMode then Bits.allOnes 64 <<< 57 else 0#64
  if ← shows (cause.hitsFree r) then anyBits 4
  if ← shows (if due == .perhaps then .debugTrapsInexact else doubt) then
  ignored : Bits 64
  index : Nat
  let all ← activeBreakpoints
  let all ← activeBreakpoints
  let all ← showsIf .disabledSlotsReported (d.dr7.enables != 0#8)
  let c ← cpu
  let d := (← regs).debug
  let d ← comparedSlots
  let doubtful := hits &&& Bits.ofFlags 4 ((long ++ ports).map fun i => (i, true))
  let dr7 := (← regs).debug.dr7
  let due := (← regs).breakpointDue
  let hits := due.hits ||| (← dropUndefined found)
  let hits := hitsAt (← activeBreakpoints).loads [la]
  let hits := r.breakpointDue.hits
  let hits ← codeHits
  let hits ← currentHits r cause
  let hits ← rangeHits la bytes kind
  let linear := w.translated.flatMap fun x =>
  let long := (r.debug.watching .code).filter fun i => r.debug.dr7.length i != 1
  let memory ← breakpoints .memory
  let numbers := (List.range' p.number.toNat (p.width.size.bits / 8)).map (Bits.ofNat 64)
  let ports := if r.cr4.de then [] else r.debug.watching .port
  let r ← regs
  let r ← regs
  let r ← regs
  let r ← regs
  let r ← regs
  let r ← regs
  let split ← quirkIf .longBreakpointSplit
  let start := Segmentation.untag (← regs) la
  let tag := tagBits (← regs) w
  let width := (← regs).addressWidth
  match w.trapFirst d with
  near : Bool
  pure ((d.watching w).map fun i =>
  pure (hitsAt (if kind == .write then all.stores else all.loads)
  pure (if all then { d with dr7.enables := Bits.allOnes 8 } else d)
  pure (if ← shows cause.keepsHits then hits ||| r.debug.dr6.hits else hits)
  pure ⟨memory, memory.filter fun b => dr7.watchesReads b.index, ← breakpoints .port⟩
  raise (.debug .singleStep)
  raiseIf (hits &&& r.debug.dr7.enabled != 0#4 && !r.systemFlags.rf) (.debug (.code hits))
  translated : List (Bits 64 × PAddr)
  w.translated.any fun x => w.translated.any fun y =>
  when (hits != 0#4) (noteHits .debugTrapsInexact hits)
  when (hits != 0#4) do when (← watched) (noteHits .plainTrapsInexact hits)
  when r.trapPending do
  whenQuirkIf .heldHitsUnnamed (r.trapDue && !r.busLockDue)
  whenQuirkIf .heldHitsUnnamed (← regs).trapDue
  whenShownIf .disabledPortBreakpoint (!ports.isEmpty) (stuck .system)
  whenShownIf .longCodeBreakpoint (!long.isEmpty) (stuck .system)
  { r with breakpointDue := if b then .perhaps else .no, busLockDue := false }
  { w with hits := w.hits ||| hitsAt bs linear }
  { w with hits := w.hits ||| hitsAt bs numbers, near := w.near || !bs.isEmpty }
  | .any _, _ | .choice _, _ | .translate _ _, _ | .fetch _, _ | .fence _, _ | .persist _, _
  | .ask (.choice d) k => (w.shows d).bind fun a => watching x w (k a)
  | .ask q k => .ask q fun a => watching x (w.after x q a) (k a)
  | .changeTlb _, _ | .readApic, _ | .writeApic _, _ | .platform _, _ => w
  | .code => if c.has .wideBreakpointMasks then 32 else 12
  | .exception (.debug cause) => do
  | .exit e => .exit e
  | .gatherDefersFault => if w.hits == 0#4 then none else some true
  | .int1 => .int1KeepsHits
  | .int1 => shows .int1KeepsControls
  | .load loc, _ => w.access x.loads loc
  | .memory => if c.has .wideBreakpointMasks || i == 0 then 32 else 0
  | .platform (.portIn p), _ | .platform (.portOut p _), _ => w.usePort x.ports p
  | .registerAccess => .systemTrapsInexact
  | .registerAccess => quirk .gdFaultNamesCode
  | .repOutlivesCode => some false
  | .repProbesTarget => if w.hits == 0#4 then none else some false
  | .ret a => .ret (a, w)
  | .rmw _ loc _, _ => w.access x.stores loc
  | .store _ bytes, _ => w.access x.stores bytes.loc
  | .taskSwitch => .debugTrapsInexact
  | .taskSwitch => anyBool
  | .translate la _, .ok a =>
  | .translatePhysical _ _, _ | .virt _, _ => w
  | _ =>
  | _ => .oldHitsKept
  | _ => 0
  | _ => none
  | _ => pure ()
  | _ => pure false
  | _ => showsBare .debugSetsBusLockBit
  | cause => showsIf .nextBreakpointReported (cause.isTrap && !r.systemFlags.rf)
  | none => .shows d
  | some b => (Prog.shows .debugTrapsInexact).bind fun free => if free then .shows d else .ret b
-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-! ## Before an instruction -/
/-! ## Noting hits -/
/-! ## What DR6 reports -/
/-! Breakpoints. One on code faults before the instruction. One on memory or a port usually traps
/-- A load of SS delays breakpoints by one instruction. -/
/-- A trap is due for the hits, or under `doubt` perhaps due. -/
/-- After a software interrupt it may name no cause. -/
/-- AMD's address tags are not compared. APM 2 5.10.4. -/
/-- Bytes that are not accessed match too, if they are `watched`. -/
/-- Clear the pending breakpoint and bus-lock traps. If `b`, a breakpoint trap may still follow. -/
/-- Code breakpoints with a length, and port breakpoints while CR4.DE is clear, need not match. -/
/-- Each byte is compared at every address that was translated to its page. -/
/-- For an instruction that names a byte without loading it. -/
/-- How many low bits of its mask a breakpoint uses. -/
/-- On the page of a byte within 64 of `la`, as unselected lanes of a vector may match too. -/
/-- Raise the pending debug trap for a data or port breakpoint or a bus lock. One that is only
/-- Record the cause in DR6, perhaps set DR6.BLD, set DR6.RTM, and clear DR7.GD and the branch
/-- Run `m` and note the breakpoints that its accesses hit. The hits are inexact under `doubt`, but
/-- The answer to `d` that puts the trap for finished parts before a later fault. A repeated
/-- The breakpoints on each kind of access. -/
/-- The choice under which DR6 may report any hits. -/
/-- The hits for DR6. Bits left by an earlier exception may stay. -/
/-- The translations so far, the breakpoints that matched, and whether any might have. -/
/-- The trap that is due may no longer name the breakpoints that matched. -/
/-- Two linear pages were translated to one physical page. -/
/-- Whether DR6 also names breakpoints on the instruction at RIP. -/
/-- While any breakpoint is enabled, the others may be compared and reported too. -/
@[expose] public section
after an access to its bytes; the manuals also let it be lost, or match other accesses nearby.
controls of DEBUGCTL. INT1 may skip each of the last three. -/
def AccessLog.access (w : AccessLog) (bs : List Breakpoint) (loc : Loc) : AccessLog :=
def AccessLog.after (w : AccessLog) (x : ActiveBreakpoints) : (q : Req) → q.Ans → AccessLog
def AccessLog.aliased (w : AccessLog) : Bool :=
def AccessLog.shows (w : AccessLog) (d : Choice) : Prog Bool :=
def AccessLog.trapFirst (w : AccessLog) : (d : Choice) → Option Bool
def AccessLog.usePort (w : AccessLog) (bs : List Breakpoint) (p : Port) : AccessLog :=
def activeBreakpoints : Sem ActiveBreakpoints := do
def Breakpoint.covers (b : Breakpoint) (la : Bits 64) : Bool :=
def Breakpoint.near (b : Breakpoint) (la : Bits 64) : Bool :=
def breakpoints (w : BreakpointKind) : Sem (List Breakpoint) := do
def checkBreakpoints : Sem Unit := do
def codeBreakpoint : Sem Unit := do
def codeHits : Sem (Bits 4) := do
def comparedSlots : Sem Debug := do
def currentHits (r : Regs) (cause : DebugCause) : Sem (Bits 4) := do
def DebugCause.heldHits (r : Regs) (cause : DebugCause) : Sem (Bits 4) := do
def DebugCause.hitsFree (r : Regs) : DebugCause → Choice
def DebugCause.keepsHits : DebugCause → Choice
def DebugCause.mayKeep : DebugCause → Sem Bool
def DebugCause.reportsCode (r : Regs) : DebugCause → Sem Bool
def DebugCause.setsBusLockBit : DebugCause → Sem Bool
def dropHeldCauses : Sem Unit := do
def dropHeldHits : Sem Unit := do
def dropUndefined (hits : Bits 4) : Sem (Bits 4) := do
def hitsAt (bs : List Breakpoint) (addresses : List (Bits 64)) : Bits 4 :=
def maskBits (c : CpuModel) (i : Nat) : BreakpointKind → Nat
def memoryBreakpoint : Sem Unit := do
def noteHits (doubt : Choice) (found : Bits 4) : Sem Unit := do
def Prog.watching {α : Type} (x : ActiveBreakpoints) (w : AccessLog) :
def rangeHits (la : Bits 64) (bytes : Nat) (kind : AccessKind) : Sem (Bits 4) := do
def reportDebug : Interrupt → Sem Unit
def reportedHits (r : Regs) (cause : DebugCause) : Sem (Bits 4) := do
def resetDue (b : Bool) (r : Regs) : Regs :=
def setDue (due : PendingBreakpoint) (r : Regs) : Regs := { r with breakpointDue := due }
def singleStepTrap : Sem Unit := do
def tagBits (r : Regs) (w : BreakpointKind) : Bits 64 :=
def watchAsRead (la : Bits 64) : Sem Unit := do
def watchingAccesses (doubt : Choice) (m : Sem Unit) : Sem Unit := do
def watchRange (watched : Sem Bool) (la : Bits 64) (bytes : Nat) (kind : AccessKind) :
end Sem
end Sem
end Sem
end X86
instruction decides at its start. SDM 2 and APM 4 VPGATHERDD, SDM 3B 20.3.1.2. -/
module
namespace Sem
namespace Sem
namespace Sem
namespace X86
open Sem
perhaps due may be skipped, and stays perhaps due while RF is set, as in a repeated instruction. -/
public import X86.Sem.Access
SDM 3B 20.3.1, APM 2 13.1.3 and 13.1.7. -/
structure AccessLog where
structure ActiveBreakpoints where
structure Breakpoint where
through two addresses. -/
under `debugTrapsInexact` if `m` switches tasks, is or follows a load of SS, or reaches a page
