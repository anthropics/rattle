











  .serializing (reg.implemented ·) (fun _ => reg.read) reg.write
  let change := v - (← reg.read)
  modifyRegs fun r => { r with tscAdjust := r.tscAdjust + change }
  stuckUnless (change == 0#64 || !(← ask .readApic).timer.countdown.hasDeadline)
  | tsc => 0x10#32
  | tsc => do return (← regs).timeStamp (← askPlatform .clock)
  | tsc => true
  | tscAdjust => 0x3B#32
  | tscAdjust => c.has .tscAdjust
  | tscAdjust => do return (← regs).tscAdjust
-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-! The time-stamp counter (APM 2 13.2.4) and its adjustment. A write to either moves both by the
/-- Changing the counter while a timer deadline is set is not modelled. -/
@[expose] public section
def implemented (c : CpuModel) : TscMsr → Bool
def index : TscMsr → Bits 32
def ofIndex (x : Bits 32) : Option TscMsr := [tsc, tscAdjust].find? (·.index == x)
def read : TscMsr → Sem (Bits 64)
def spec (reg : TscMsr) : MsrSpec :=
def write (reg : TscMsr) (v : Bits 64) : Sem Unit := do
end TscMsr
end X86.Insn
inductive TscMsr | tsc | tscAdjust
module
namespace TscMsr
namespace X86.Insn
open Sem
public import X86.Machine.ApicRules
public import X86.Msr.MsrSpec
same amount, and leaves the clock itself alone. SDM 3B 20.17.3. -/
