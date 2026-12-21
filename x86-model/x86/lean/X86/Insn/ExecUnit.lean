-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
module

public import X86.Insn.Simd.MmxOperand
public import X86.Insn.Simd.SimdMove
public import X86.Syntax.Instr

/-! The registers that each instruction uses beyond the general ones. The operating system must
have enabled them. -/

@[expose] public section
namespace X86
namespace Insn
open Sem

inductive ExecUnit
  | general
  | x87
  | fwait
  | mmx
  | simd (encoding : Encoding)
  /-- Naming a register twice gives #UD, before or after the other faults. -/
  | simdDistinct (encoding : Encoding) (repeated : Bool)
  | sseAndMmx
  /-- MMX counts as used under `choice`. -/
  | sseAndMmxIf (choice : Choice)
  /-- MMX, and on some processors SSE. -/
  | maskmovq
  /-- VLDMXCSR and VSTMXCSR, which some processors run without AVX state. -/
  | vexMxcsr
  | amx
  | xsave
  /-- XGETBV and XSETBV ignore CR0.TS. -/
  | xcr

def requireXsave : Sem Unit := do udIf (!(← regs).cr4.osxsave)

/-- Fault if the registers are disabled. MMX then takes over the x87 registers. SDM 3A 2.5. -/
def ExecUnit.enter : ExecUnit → Sem Unit
  | .general => pure ()
  | .x87 => do
    let r ← regs
    nmIf (r.cr0.em || r.cr0.ts)
  | .fwait => do
    let r ← regs
    nmIf (r.cr0.mp && r.cr0.ts)
  | .mmx => beginMmx
  | .simd encoding | .simdDistinct encoding false => requireSimd encoding
  | .simdDistinct encoding true => do
    whenShown .repeatCheckedLast (requireSimd encoding)
    ud
  | .sseAndMmx => do
    requireSimd .legacy
    beginMmx
  | .sseAndMmxIf choice => do
    requireSimd .legacy
    whenShown choice beginMmx
  | .maskmovq => do
    whenShownIf .maskmovqNeedsSse (!(← regs).cr4.osfxsr) (requireSimd .legacy)
    beginMmx
  | .vexMxcsr => do
    let r ← regs
    -- Where VEX may need SSE, CR0.EM usually bars these forms.
    udIf (← usuallyIf .vexMxcsrIgnoresEm true (r.cr0.em && (← quirk .avxMayNeedSse)))
    if r.cr4.osxsave && !r.xcr0.avx && (← quirk .mxcsrIgnoresXcr0) then do
      udIf (← shows .vexMxcsrNeedsAvx)
      nmIf r.cr0.ts
    else requireSimd .vex
  | .amx => do
    let r ← regs
    udIf (!(r.cr4.osxsave && r.xcr0.tilecfg && r.xcr0.tiledata))
  | .xsave => do
    requireXsave
    nmIf (← regs).cr0.ts
  | .xcr => requireXsave

/-! ## The unit of each instruction -/

def OrMmx.unit {α : Type} (encoding : α → Encoding) : OrMmx α → ExecUnit
  | .mmx _ _ => .mmx
  | .vec v => .simd (encoding v)

def Operands.sharesDst (v : Operands) : Bool := v.left == v.dst || v.right.names v.dst

def MmxMove.unit : MmxMove → ExecUnit
  | .movq2dq _ _ | .movdq2q _ _ => .sseAndMmx
  | .maskmovq _ _ _ _ => .maskmovq
  | _ => .mmx

def SimdMove.unit : SimdMove → ExecUnit
  | .vgatherVex _ _ _ dst src mask =>
    .simdDistinct .vex (dst == src.index || mask == dst || mask == src.index)
  | .vgather _ _ _ dst src _ => .simdDistinct .evex (dst == src.index)
  | i => .simd i.shape.encoding

def SimdInt.unit : SimdInt → ExecUnit
  | .binary _ _ v => v.unit Packed.encoding
  | .unary _ _ v => v.unit Unary.encoding
  | .horizontal _ v => v.unit Packed.encoding
  | .shift _ _ v | .pmadd _ v => v.unit Packed.encoding
  | .shiftImm _ _ v _ => v.embed.unit Unary.encoding
  | .psadbw v => v.unit Unmasked.encoding
  | .floatLogic _ _ v => .simd v.encoding
  | .doubleShift _ _ v | .doubleShiftImm _ _ v _ | .vpdp _ _ _ _ v | .vpmadd52 _ v
  | .vpternlog _ v _ => .simd v.encoding
  | .slidingSum _ v _ => .simd v.encoding
  | .vbmac _ v => .simd v.encoding
