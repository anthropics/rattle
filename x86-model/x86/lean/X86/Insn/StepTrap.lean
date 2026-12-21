











    .interruptible
    .retried
    else if start.inV86Mode && start.cr4.vme then anyBool
    else showsBare .taskEffectsFree
    else showsIf .kernelBranchStepFree (!fred)
    if (← quirk .taskSwitchEndsStep) && start.interruptShadow != .movSs then pure false
    if fred then pure false else do usually .kernelBranchStepFree (← i.singleStepTrap start)
    if i.switchedTask start (← regs) then showsBare .taskEffectsFree
    if ← f.taken then pure true else showsIf d f.conditional
    let d := if start.trapPending then Choice.untakenBranchTrapsIfHeld else .untakenBranchTraps
    | .cfcmov cond => if before && !cond.holds start.flags then anyBool else pure before
    | .int | .syscall => if postponed then shows .heldStepTraps else pure after
    | .interruptible => if before && restarts then anyBool else pure before
    | .mwait => do return before && !(← skipsDebug)
    | .near _ | .farTransfer | .uiret | .plain => pure before
    | .retried => pure (before && !restarts)
    | .sysenter | .int1 => pure after
    | .xbegin => do return before && !(← showsIf .xbeginSkipsStep (start.interruptShadow != .movSs))
  /-- Far JMP, CALL or RET, IRET, ERETS or ERETU. -/
  /-- INT n, INT3 or INTO. -/
  /-- It is itself a debug exception, so no held trap follows it. -/
  /-- It may run again before it is done. -/
  /-- It may stop to let an interrupt in. -/
  /-- SYSCALL or SYSRET. -/
  /-- SYSENTER or SYSEXIT. -/
  else i.singleStepTrap start
  else if i.writesMsr && now.debug.debugCtl.btf != start.debug.debugCtl.btf then anyBool
  else if start.debug.debugCtl.btf then i.branchStepTrap start
  else match i.control with
  if !start.systemFlags.tf && !now.systemFlags.tf then pure false
  if i.switchedTask start (← regs) then do
  let after := (← regs).systemFlags.tf
  let before := start.systemFlags.tf
  let fred := start.cr4.fred && start.efer.lma
  let now ← regs
  let postponed := before && !after && start.interruptShadow == .movSs && !start.cr4.fred
  let restarts := (← regs).rip == start.rip
  match i.control with
  | .branch i => .near i
  | .far (.int _) | .far .int3 | .far .into => .int
  | .far (.jmpFar _ _) | .far (.callFar _ _) | .far (.retFar _ _) | .far (.iret _)
  | .far .int1 => .int1
  | .far .into | .far (.bound _ _ _) | .segment (.arpl _ _) => .plainTrapsInexact
  | .far .syscall | .privileged (.sysret _) => .syscall
  | .far .sysenter | .privileged (.sysexit _) => .sysenter
  | .far _ | .flag _ | .segment _ | .cache _ | .system _ | .privileged _ => .systemTrapsInexact
  | .farTransfer | .int1 => i.singleStepTrap start
  | .int => do
  | .move (.cfcmovcc cond _ _) => .cfcmov cond
  | .move (.enqcmd _ _ _) | .system (.urdmsr _ _) | .system (.uwrmsr _ _) | .system (.ptwrite _ _)
  | .mwait | .interruptible | .retried | .cfcmov _ | .plain => pure false
  | .near f => do
  | .port _ | .cache (.clzero _ _) | .state (.fxrstor _ _) | .state (.xrstor _ _ _)
  | .privileged (.ltr _) | .svm (.vmload _) => false
  | .privileged (.wrmsrnsImm _ _) => true
  | .privileged .erets | .privileged .eretu => .farTransfer
  | .privileged .tlbsync | .simdFloat _ | .simdCompare _ | .simdMove (.vmaskmovStore _ _ _ _ _) =>
  | .privileged .wbnoinvd | .privileged .repneWbinvd =>
  | .privileged .wrmsr | .privileged .wrmsrns | .privileged .wrmsrlist
  | .segment (.movToSeg .ss _) | .segment (.popSeg _ .ss) | .privileged .wbinvd
  | .string s => if s.single then .plainTrapsInexact else .debugTrapsInexact
  | .syscall | .sysenter =>
  | .tsx (.xbegin _) => .xbegin
  | .uintr .uiret => .uiret
  | .uiret | .xbegin => anyBool
  | .wait .mwait | .wait .mwaitx => .mwait
  | .wait _ | .tsx _ | .cet _ | .uintr _ | .vmx _ | .svm _ | .confidential _ => .debugTrapsInexact
  | _ => .plain
  | _ => .plainTrapsInexact
  | _ => false
  | _ => now.tr.selector.index != start.tr.selector.index
  | cfcmov (cond : Cond)
  | farTransfer
  | int
  | int1
  | interruptible
  | mwait
  | near (i : Branch)
  | plain
  | retried
  | syscall
  | sysenter
  | uiret
  | xbegin
-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-! Debug traps that follow an instruction. -/
/-- Apart from LTR and VMLOAD, only a task switch changes TR. -/
/-- The choice under which a breakpoint on the operands is inexact. -/
/-- The kinds of instruction that stepping tells apart. -/
/-- The same when only branches are stepped. System calls and their returns usually count and
/-- Whether a trap follows an instruction that starts or ends with TF set: usually if it starts
/-- With TF set, an MSR write that flips DEBUGCTL.BTF may trap or not. -/
@[expose] public section
def Instr.branchStepTrap (start : Regs) (i : Instr) : Sem Bool :=
def Instr.control : Instr → ControlKind
def Instr.singleStepTrap (start : Regs) (i : Instr) : Sem Bool := do
def Instr.stepTrap (start : Regs) (i : Instr) : Sem Bool := do
def Instr.switchedTask (start now : Regs) : Instr → Bool
def Instr.trapChoice : Instr → Choice
def Instr.writesMsr : Instr → Bool
end X86
inductive Insn.ControlKind
INT does not, but may if it switches tasks or CR4.VME may redirect it. Entries under FRED never do.
module
namespace X86
One that runs again traps once it is done. SDM 3B 20.3.1.4, APM 2 13.1.4, APX 4.2.8. -/
open Insn Sem
public import X86.Insn.General.Branch
public import X86.Insn.General.StringInstr
public import X86.Insn.System.WaitInstr
public import X86.Syntax.Instr
SDM 3A 8.3.3, 3B 20.4.3, APM 2 13.1.6. -/
so. A second load of SS, or a cache flush, that stops to let an interrupt in may or may not trap.
