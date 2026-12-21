-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
module

public import X86.Insn.General.Branch
public import X86.Insn.General.StringInstr
public import X86.Insn.System.WaitInstr
public import X86.Syntax.Instr

/-! Debug traps that follow an instruction. -/

@[expose] public section
namespace X86
open Insn Sem

/-- The choice under which a breakpoint on the operands is inexact. -/
def Instr.trapChoice : Instr → Choice
  | .string s => if s.single then .plainTrapsInexact else .debugTrapsInexact
  | .port _ | .cache (.clzero _ _) | .state (.fxrstor _ _) | .state (.xrstor _ _ _)
  | .move (.enqcmd _ _ _) | .system (.urdmsr _ _) | .system (.uwrmsr _ _) | .system (.ptwrite _ _)
  | .wait _ | .tsx _ | .cet _ | .uintr _ | .vmx _ | .svm _ | .confidential _ => .debugTrapsInexact
  | .far .into | .far (.bound _ _ _) | .segment (.arpl _ _) => .plainTrapsInexact
  | .far _ | .flag _ | .segment _ | .cache _ | .system _ | .privileged _ => .systemTrapsInexact
  | _ => .plainTrapsInexact

/-- The kinds of instruction that stepping tells apart. -/
inductive Insn.ControlKind
  | near (i : Branch)
  /-- Far JMP, CALL or RET, IRET, ERETS or ERETU. -/
  | farTransfer
  /-- INT n, INT3 or INTO. -/
  | int
  /-- SYSCALL or SYSRET. -/
  | syscall
  /-- SYSENTER or SYSEXIT. -/
  | sysenter
  /-- It is itself a debug exception, so no held trap follows it. -/
  | int1
  | uiret
  | xbegin
  | mwait
  /-- It may stop to let an interrupt in. -/
  | interruptible
  /-- It may run again before it is done. -/
  | retried
  | cfcmov (cond : Cond)
  | plain

def Instr.control : Instr → ControlKind
  | .branch i => .near i
  | .far (.jmpFar _ _) | .far (.callFar _ _) | .far (.retFar _ _) | .far (.iret _)
  | .privileged .erets | .privileged .eretu => .farTransfer
  | .far (.int _) | .far .int3 | .far .into => .int
  | .far .syscall | .privileged (.sysret _) => .syscall
  | .far .sysenter | .privileged (.sysexit _) => .sysenter
  | .far .int1 => .int1
  | .uintr .uiret => .uiret
  | .tsx (.xbegin _) => .xbegin
  | .wait .mwait | .wait .mwaitx => .mwait
  | .segment (.movToSeg .ss _) | .segment (.popSeg _ .ss) | .privileged .wbinvd
  | .privileged .wbnoinvd | .privileged .repneWbinvd =>
    .interruptible
  | .privileged .tlbsync | .simdFloat _ | .simdCompare _ | .simdMove (.vmaskmovStore _ _ _ _ _) =>
