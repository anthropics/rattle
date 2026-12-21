-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
module

public import X86.Sem.Sem
public import X86.State.Mode

/-! Common faults and checks. Privilege level 0 is the kernel and 3 is user code. -/

@[expose] public section
namespace X86.Sem

abbrev ud {α : Type} : Sem α := raise .invalidOpcode

abbrev udIf (b : Bool) : Sem Unit := raiseIf b .invalidOpcode

abbrev nmIf (disabled : Bool) : Sem Unit := raiseIf disabled .deviceNotAvailable

abbrev alignmentFault {α : Type} : Sem α := raise (.alignmentCheck false)

abbrev gp {α : Type} : Sem α := raise (.generalProtection .zero)

def gpIf (violated : Bool) : Sem Unit := raiseIf violated (.generalProtection .zero)

/-- For values the manuals neither clearly allow nor clearly refuse. -/
def mayGpIf (doubtful : Bool) : Sem Unit := when doubtful (maybe gp)

def requireCpl0 : Sem Unit := do gpIf ((← regs).cpl != ring0)

def requireTsc : Sem Unit := do when (← regs).cr4.tsd requireCpl0

abbrev stuckIf (b : Bool) : Sem Unit := when b (stuck .system)

def stuckUnless (b : Bool) : Sem Unit := stuckIf !b
