-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
module

public import X86.Insn.StepTrap
public import X86.Machine.Processor
public import X86.Virt.Common

/-! The four branch records, which are followed in guests and in the kernels of their hosts.
Task switches and events other than #DB make them unknown. APM 2 13.1.6 and 15.23. -/

@[expose] public section
namespace X86
open Insn Sem

def Regs.forgetBranches (r : Regs) : Regs := { r with virt.branches := [] }

abbrev Regs.followsBranches (r : Regs) : Bool := r.efer.svme && r.debug.debugCtl.lbr

def Regs.beforeEvent (r : Regs) : Regs := if r.followsBranches then r.forgetBranches else r

/-- The registers from which the work at an entry point starts. -/
def Regs.before (r : Regs) : EntryPoint → Regs
  | .instruction | .exception (.debug _) | .accepted (.diverted _) _ => r
  | _ => r.beforeEvent

namespace Virt

/-- The bits above an address may hold flags. -/
def branchRecord (x : Bits 64) : Sem (Bits 64) := do
  disturb (~~~bitsBelow (← cpu).linearBits) x

def readBranch (k : Nat) : Sem (Bits 64) := do orAny ((← regs).virt.branches.drop k).head?

def branchNumber (index : Bits 32) : Option Nat :=
