




      let low ← readMem size.size bounds
      pure low
      raiseIf (Bits.slt (← readMem size.size (bounds.plus size.size.bytes)) x) .boundRange
      whenQuirk .lowerBoundFirst (raiseIf (Bits.slt x low) .boundRange)
    let lower := do
    let upper := do
    let x ← readGpr size.size index
    raiseIf (Bits.slt x (← inTurn .partOrderFree lower upper).1) .boundRange
  | .bound size index bounds => do
  | .callFar size target => target.follow (farCall size.size)
  | .int vector => execInt (.software .interrupt vector)
  | .int1 => softwareInterrupt .int1
  | .int3 => softwareInterrupt .int3
  | .into => do when (← regs).flags.of (softwareInterrupt .into)
  | .iret size => execIret size.size
  | .jmpFar _ target => target.follow farJump
  | .retFar size popBytes => farReturn size.size popBytes
  | .syscall => execSyscall
  | .sysenter => execSysenter
-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-! Far transfers, software interrupts and system calls. -/
@[expose] public section
def FarInstr.run : FarInstr → Sem Unit
end X86.Insn
module
namespace X86.Insn
open Sem
public import X86.Insn.System.KernelEntry
