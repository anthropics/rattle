




    jump (r.addressWidth.wrap (r.rip + offset))
    let disabled ← MsrSwitch.anyApplies MsrSwitch.transactionsAbort
    let elided ← showsIf .lockElided ((← cpu).has .hle)
    let r ← regs
    setOnlyFlag .zf (!elided)
    stuckUnless (disabled || (← cpu).has .rtmAlwaysAborts)
    whenShown .xbeginResetsTracker (setTracker .idle)
    writeGpr .b32 .rax 0#32
  | .xabort _ | .xsusldtrk | .xresldtrk => pure ()
  | .xbegin offset => do
  | .xend => gp
  | .xtest => do
-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-! Transactions. No modelled state has an RTM transaction. A lock that HLE elides shows only in
@[expose] public section
def TsxInstr.run : TsxInstr → Sem Unit
end X86.Insn
module
namespace X86.Insn
open Sem
public import X86.Insn.ReadWrite
public import X86.Msr.MsrSwitch
public import X86.Sem.Stack
public import X86.Syntax.System
XTEST. -/
