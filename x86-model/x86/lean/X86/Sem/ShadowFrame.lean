-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
module

public import X86.Sem.ControlFlow
public import X86.Sem.Order

/-! Far transfers keep CS, the linear return address and the old stack top on the shadow stack.
A kernel shadow stack starts at a token: its own address, with bit 0 set while it is in use.
Each action runs once CS has changed; `old` is the state before.
SDM 1 18.2.3, APM 2 18.4 to 18.6. -/

@[expose] public section
namespace X86.Sem

/-- Set or clear the busy bit of a valid token; returns whether it was valid. -/
def markToken (ssp : Bits 64) (busy : Bool) : Sem Bool := do
  let expected := ssp.setBit 0 (!busy)
  let loc ← locateShadow ssp 8 .shadowWrite
  pure ((← lockedRmw loc fun t => if t == expected then ssp.setBit 0 busy else t) == expected)

/-- A fault on the token's address may come first. -/
def refuseToken (ssp : Bits 64) (refused : Exception) : Sem Unit := do
  maybe (void (locateShadow ssp 8 .shadowWrite))
  raise refused

/-- Switch to the stack that starts at a free token. -/
def takeToken (ssp : Bits 64) (throughGate : Bool) (refused : Exception) : Sem Unit := do
  setSsp ssp
  let high := (← regs).sspTooHigh
  when (high && !(← showsIf .farShadowWhole (high && throughGate))) (refuseToken ssp refused)
  raiseIf (!(← markToken ssp true)) refused

/-- Clear the busy bit of a valid token at `ssp`. -/
def freeToken (old : Regs) (ssp : Bits 64) : Sem Unit :=
  void (withRegs old (markToken ssp false))

/-- In long mode the address is made canonical. SDM 2A INT n. -/
def saveUserSsp (old : Regs) : Sem Unit := do
  let adjusted := (← cpu).signExtend old.ssp
  let loose := adjusted != old.ssp && !old.efer.lma
  let ssp ← if loose then anyOf adjusted [old.ssp] else pure adjusted
  modifyRegs fun r => { r with cet := r.cet.save ring3 ssp }

/-- Outside long mode SDM 4 Table 2-2 drops the upper half; SDM 2A CALL checks it. -/
def savedSsp (level : Bits 2) : Sem (Bits 64) := do
  let r ← regs
  let ssp := r.cet.plSsp.get level
  if r.efer.lma || (← showsIf .farShadowWhole (!r.efer.lma)) then pure ssp else mayNarrow ssp

/-- `shows d`, but either answer in a task switch. -/
def showsOutsideTask (d : Choice) : Sem Bool := do
  if (← regs).tr.selector.index == (← startRegs).tr.selector.index then shows d else anyBool

/-- The token and a frame should fit in one aligned block of 32 bytes, which not every processor
checks. -/
def claimShadow (ssp : Bits 64) (framed : Bool) (blockChecked : Choice) (refused : Exception) :
    Sem Unit := do
  when (ssp.toNat % 8 != 0) (refuseToken ssp refused)
  raiseIf (← showsIf blockChecked (ssp.toNat % 32 != 24)) refused
  when framed do
    when (← showsOutsideTask .shadowSlotCheckedFirst)
      (void (locateShadow (ssp - 24#64) 8 .shadowWrite))
  takeToken ssp true refused

/-- FRED saves `info` above the selector. Four zero bytes pad a misaligned stack, and may be
written first on an aligned one. One that was just `claimed` need not be padded. -/
def pushShadowFrame (old : Regs) (info : Bits 48) (claimed : Bool) : Sem Unit := do
  let ssp := (← regs).ssp
  let top := (ssp &&& ~~~7#64) - 24#64
  let caller := Segmentation.instructionStart old
  let pad := storeShadow (ssp - 4#64) 0#32
  if ssp.bit 2 then pad else if claimed then maybe pad else whenShown .shadowPaddedAlways pad
  let slot := fun offset (v : Bits 64) => do
    pure (DataMove.mk (.value v) (← locateShadow (top + offset) 8 .shadowWrite))
  storeFrame (← showsOutsideTask .shadowFramePushedInOrder)
    [slot 16#64 (info ++ old.cs.selector.toBits), slot 8#64 caller, slot 0#64 old.ssp] (pure ())
  addSsp (top - ssp)

/-- The return address is saved whole or cut to the `size` of the pushes. -/
def mayCutReturn (old : Regs) (size : Size) : Sem Regs := do
  let cut := Bits.zext 64 (Bits.zext size.bits old.rip)
  pure (if ← showsIf .shadowReturnCut (cut != old.rip) then { old with rip := cut } else old)

/-- The saved pointer may outlast a fault. SDM 2A INT. -/
def mayKeepUserSsp : Sem Unit := do
  let ssp := (← regs).cet.plSsp.get ring3
  maybe (persist fun r => { r with cet := r.cet.save ring3 ssp })

/-- Each step may go by the level of the old stack segment instead (SDM 2A INT n), except where
SYSRET leaves the kernel's segment in place. -/
def leavesUser (old : Regs) : Sem Bool := do
  let leaves := old.inUserMode && !(← regs).inUserMode
  let odd := !old.efer.lma && old.ss.dpl != ring3 && !(← quirk .sysretKeepsStackSegment)
  if leaves && odd then anyBool else pure leaves
