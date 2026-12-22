





























      (dedicated.or usual).toList
      (void (locateShadow (ssp - 24#64) 8 .shadowWrite))
      pushShadowFrame (← mayCutReturn old size) 0#48 (dedicated.or usual).isSome
    [slot 16#64 (info ++ old.cs.selector.toBits), slot 8#64 caller, slot 0#64 old.ssp] (pure ())
    if next == left then maybe touch else if old.cr4.fred then maybe free else free
    let checked := if ← leavesUser old then Choice.bareTokenBlockChecked else .tokenBlockChecked
    let framed := !(← leavesUser old)
    let usual ← if r.cpl == old.cpl then pure none else do pure (some (← savedSsp r.cpl))
    let x ← orLoad (fun _ => shadowToResume old) (0, early)
    pure (DataMove.mk (.value v) (← locateShadow (top + offset) 8 .shadowWrite))
    Sem Unit := do
    Sem Unit := do
    Sem.forM (fun ssp => claimShadow ssp framed checked (.generalProtection .zero))
    when (← showsOutsideTask .shadowSlotCheckedFirst)
    when active (resumeShadowAt kind x.1)
    when framed do
    when old.shadowActive do releaseShadow (← leavingState old) kind x.1 x.2
    when saves mayKeepUserSsp
  (cs caller ssp : Bits 64)
  addSsp (top - ssp)
  deriving DecidableEq
  else do pure (← withRegs (← leavingState old) (popShadowFrame r 0#48), ← pastFrame old)
  else when (kind == .iret && old.efer.lma) do
  f.cs == info ++ new.cs.selector.toBits && f.caller == Segmentation.instructionStart new
  gpIf (high && !(← showsIf .highShadowOnReturn (high && !r.efer.lma)))
  gpIf (r.in64BitMode && !Segmentation.canonical r ssp)
  if (← regs).cpl != old.cpl then free
  if (← regs).tr.selector.index == (← startRegs).tr.selector.index then shows d else anyBool
  if leaves && odd then anyBool else pure leaves
  if old.shadowEnabled && old.inV86Mode then anyBool else pure old.shadowActive
  if r.efer.lma || (← showsIf .farShadowWhole (!r.efer.lma)) then pure ssp else mayNarrow ssp
  if r.inUserMode && !old.inUserMode then do pure (← savedSsp ring3, old.ssp)
  if ssp.bit 2 then pad else if claimed then maybe pad else whenShown .shadowPaddedAlways pad
  let (cs, caller, ssp) ← par (word 16#64) (par (word 8#64) (word 0#64))
  let active := r.shadowActive
  let adjusted := (← cpu).signExtend old.ssp
  let caller := Segmentation.instructionStart old
  let cut := Bits.zext 64 (Bits.zext size.bits old.rip)
  let expected := ssp.setBit 0 (!busy)
  let f ← ShadowFrame.read
  let free := freeToken old left
  let high := (← regs).sspTooHigh
  let high := r.sspTooHigh
  let leaves := old.inUserMode && !(← regs).inUserMode
  let loc ← locateShadow ssp 8 .shadowWrite
  let loose := adjusted != old.ssp && !old.efer.lma
  let odd := !old.efer.lma && old.ss.dpl != ring3 && !(← quirk .sysretKeepsStackSegment)
  let pad := storeShadow (ssp - 4#64) 0#32
  let r ← regs
  let r ← regs
  let r ← regs
  let r ← regs
  let r ← regs
  let saves ← leavesUser old
  let slot := fun offset (v : Bits 64) => do
  let ssp := (← regs).cet.plSsp.get ring3
  let ssp := (← regs).ssp
  let ssp := (← regs).ssp
  let ssp := r.cet.plSsp.get level
  let ssp ← if loose then anyOf adjusted [old.ssp] else pure adjusted
  let top := (ssp &&& ~~~7#64) - 24#64
  let touch := void (withRegs old (locateShadow left 8 .shadowWrite))
  let whole := old.ssp + 24#64
  let wide ← showsIf .farShadowWhole (old.efer.lma && !old.in64BitMode)
  let word := fun offset => loadShadow 64 (ssp + offset)
  maybe (persist fun r => { r with cet := r.cet.save ring3 ssp })
  maybe (void (locateShadow ssp 8 .shadowWrite))
  mayGpIf (!active && { r with cpl := ring3 }.sspTooHigh && (← quirk .narrowCetDiffers))
  modifyRegs fun r => { r with cet := r.cet.save ring3 ssp }
  pure ((← lockedRmw loc fun t => if t == expected then ssp.setBit 0 busy else t) == expected)
  pure (if wide then { old with cs := .flatCode64 old.cs.selector old.cpl } else old)
  pure (if ← showsIf .farShadowWhole (!old.in64BitMode) then whole else old.addressWidth.wrap whole)
  pure (if ← showsIf .shadowReturnCut (cut != old.rip) then { old with rip := cut } else old)
  pure f.ssp
  pure ⟨cs, caller, ssp⟩
  raise refused
  raiseIf (!(← markToken ssp true)) refused
  raiseIf (!f.returnsTo new info || f.ssp.toNat % 4 != 0) (.controlProtection .farReturn)
  raiseIf (old.shadowActive && old.ssp.toNat % 8 != 0) (.controlProtection .farReturn)
  raiseIf (← showsIf blockChecked (ssp.toNat % 32 != 24)) refused
  setSsp ssp
  setSsp ssp
  storeFrame (← showsOutsideTask .shadowFramePushedInOrder)
  takeToken ssp true refused
  void (withRegs old (markToken ssp false))
  when ((← hadShadow old) && saves) (saveUserSsp old)
  when (high && !(← showsIf .farShadowWhole (high && throughGate))) (refuseToken ssp refused)
  when (high && kind == .iret) (maybe (raise (.controlProtection .farReturn)))
  when (old.shadowActive || active) do
  when (old.shadowEnabled && old.inV86Mode) (maybe (saveUserSsp old))
  when (ssp.toNat % 8 != 0) (refuseToken ssp refused)
  when (← regs).shadowActive (setSsp 0#64)
  when framed do
  when old.shadowActive (saveUserSsp old)
  when r.shadowActive do
-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-! Far transfers keep CS, the linear return address and the old stack top on the shadow stack.
/-- `shows d`, but either answer in a task switch. -/
/-- A fault on the token's address may come first. -/
/-- After a call or interrupt, which may name a `dedicated` stack, and may save the user SSP from
/-- After a far return, which may have found the stacks `early`. A pointer above 4 GB may fault even
/-- After SYSCALL or SYSENTER, which may leave virtual-8086 mode before saving. -/
/-- Clear the busy bit of a valid token at `ssp`. -/
/-- Each step may go by the level of the old stack segment instead (SDM 2A INT n), except where
/-- For a stack that is too high, both manuals give IRET #GP in one place and #CP in another. -/
/-- FRED saves `info` above the selector. Four zero bytes pad a misaligned stack, and may be
/-- Free the stack left behind; within a level only IRET in long mode does. APM 3 IRET also
/-- In long mode the address is made canonical. SDM 2A INT n. -/
/-- In virtual-8086 mode a shadow stack that is enabled may count. -/
/-- Outside long mode SDM 4 Table 2-2 drops the upper half; SDM 2A CALL checks it. -/
/-- Set or clear the busy bit of a valid token; returns whether it was valid. -/
/-- Switch to the stack that starts at a free token. -/
/-- The return address is saved whole or cut to the `size` of the pushes. -/
/-- The saved pointer may outlast a fault. SDM 2A INT. -/
/-- The stack top saved in a frame that must match the return address in `new`. -/
/-- The stack top to return to, and the one left behind. -/
/-- The state in which a far return reaches the stack it leaves. -/
/-- The token and a frame should fit in one aligned block of 32 bytes, which not every processor
@[expose] public section
A kernel shadow stack starts at a token: its own address, with bit 0 set while it is in use.
checks. -/
def claimShadow (ssp : Bits 64) (framed : Bool) (blockChecked : Choice) (refused : Exception) :
def enterShadow (old : Regs) (size : Size) (dedicated : Option (Bits 64)) : Sem Unit := do
def enterShadowFast (old : Regs) : Sem Unit := do
def freeToken (old : Regs) (ssp : Bits 64) : Sem Unit :=
def hadShadow (old : Regs) : Sem Bool :=
def leavesUser (old : Regs) : Sem Bool := do
def leavingState (old : Regs) : Sem Regs := do
def markToken (ssp : Bits 64) (busy : Bool) : Sem Bool := do
def mayCutReturn (old : Regs) (size : Size) : Sem Regs := do
def mayKeepUserSsp : Sem Unit := do
def pastFrame (old : Regs) : Sem (Bits 64) := do
def popShadowFrame (new : Regs) (info : Bits 48) : Sem (Bits 64) := do
def pushShadowFrame (old : Regs) (info : Bits 48) (claimed : Bool) : Sem Unit := do
def refuseToken (ssp : Bits 64) (refused : Exception) : Sem Unit := do
def releaseShadow (old : Regs) (kind : FarReturn) (next left : Bits 64) : Sem Unit := do
def resumeShadowAt (kind : FarReturn) (ssp : Bits 64) : Sem Unit := do
def returnShadow (old : Regs) (kind : FarReturn) (early : Option (Bits 64 × Bits 64)) :
def savedSsp (level : Bits 2) : Sem (Bits 64) := do
def saveUserSsp (old : Regs) : Sem Unit := do
def ShadowFrame.read : Sem ShadowFrame := do
def ShadowFrame.returnsTo (f : ShadowFrame) (new : Regs) (info : Bits 48) : Bool :=
def shadowToResume (old : Regs) : Sem (Bits 64 × Bits 64) := do
def showsOutsideTask (d : Choice) : Sem Bool := do
def takeToken (ssp : Bits 64) (throughGate : Bool) (refused : Exception) : Sem Unit := do
Each action runs once CS has changed; `old` is the state before.
end X86.Sem
if only user code has a shadow stack (AMD erratum 1373). -/
inductive FarReturn | ret | iret
module
namespace X86.Sem
public import X86.Sem.ControlFlow
public import X86.Sem.Order
SDM 1 18.2.3, APM 2 18.4 to 18.6. -/
structure ShadowFrame where
SYSRET leaves the kernel's segment in place. -/
touches the token slot of a stack it stays on. With FRED it may ignore tokens (SDM 3A 8.5.1). -/
virtual-8086 mode. -/
written first on an aligned one. One that was just `claimed` need not be padded. -/
