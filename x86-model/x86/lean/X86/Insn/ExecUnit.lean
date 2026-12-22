





















      nmIf r.cr0.ts
      udIf (← shows .vexMxcsrNeedsAvx)
    -- Where VEX may need SSE, CR0.EM usually bars these forms.
    .simdDistinct .vex (dst == src.index || mask == dst || mask == src.index)
    beginMmx
    beginMmx
    else requireSimd .vex
    if r.cr4.osxsave && !r.xcr0.avx && (← quirk .mxcsrIgnoresXcr0) then do
    let r ← regs
    let r ← regs
    let r ← regs
    let r ← regs
    nmIf (r.cr0.em || r.cr0.ts)
    nmIf (r.cr0.mp && r.cr0.ts)
    nmIf (← regs).cr0.ts
    requireSimd .legacy
    requireSimd .legacy
    requireXsave
    ud
    udIf (!(r.cr4.osxsave && r.xcr0.tilecfg && r.xcr0.tiledata))
    udIf (← usuallyIf .vexMxcsrIgnoresEm true (r.cr0.em && (← quirk .avxMayNeedSse)))
    whenShown .repeatCheckedLast (requireSimd encoding)
    whenShown choice beginMmx
    whenShownIf .maskmovqNeedsSse (!(← regs).cr4.osfxsr) (requireSimd .legacy)
  -- Mask registers are part of the AVX-512 state, whatever the encoding.
  -- The destination may not be a source. SDM 2 VFMULCPH.
  /-- MMX counts as used under `choice`. -/
  /-- MMX, and on some processors SSE. -/
  /-- Naming a register twice gives #UD, before or after the other faults. -/
  /-- VLDMXCSR and VSTMXCSR, which some processors run without AVX state. -/
  /-- XGETBV and XSETBV ignore CR0.TS. -/
  | .addsub _ v | .horizontal _ _ v | .dpp _ v _ _ | .cmpPacked _ _ v => .simd v.encoding
  | .aes _ v | .sm4 _ v | .pclmulqdq v _ _ => .simd v.encoding
  | .aesimc encoding _ _ | .aeskeygenassist encoding _ _ _ => .simd encoding
  | .amx => do
  | .amx _ => .amx
  | .binary _ _ v => v.unit Packed.encoding
  | .binaryPacked _ _ v => .simd v.encoding
  | .blend _ v _ => .simd v.encoding
  | .blendv _ v => .simd v.sources.encoding
  | .cmpScalar _ _ v => .simd v.encoding
  | .cmpScalarToMask _ _ _ _ _ _ | .cmpPackedToMask _ _ _ | .vcomx _ _ _ _ => .simd .evex
  | .comis _ _ _ right => .simd right.encoding
  | .complexPacked _ v => .simdDistinct v.encoding (v.operands FloatSource.source .b32).sharesDst
  | .complexScalar _ v => .simdDistinct v.encoding (v.operands FloatScalar.source .b32).sharesDst
  | .crypto i => i.unit
  | .dotPairs _ v => .simd v.encoding
  | .doubleShift _ _ v | .doubleShiftImm _ _ v _ | .vpdp _ _ _ _ v | .vpmadd52 _ v
  | .emms => .mmx
  | .estimatePacked _ v => .simd v.encoding
  | .estimateScalar _ v => .simd v.encoding
  | .fineEstimatePacked _ _ v => .simd v.encoding
  | .fineEstimateScalar _ _ v => .simd v.encoding
  | .floatLogic _ _ v => .simd v.encoding
  | .fpclassScalar _ _ _ _ _ | .fpclassPacked _ _ _ _ _ _ => .simd .evex
  | .fromGpr _ _ _ v => .simd v.encoding
  | .fromGprStatic _ _ _ _ _ _ _ | .toGprSaturated _ _ _ _ _ | .vcvtps2phSae _ _ _ _ => .simd .evex
  | .fromMmx .double _ (.mem _) => .sseAndMmxIf .cvtpi2pdEntersMmx
  | .fromMmx .single _ (.mem _) => .sseAndMmxIf .cvtpi2psEntersMmx
  | .fromMmx _ _ (.reg _) | .toMmx _ _ _ _ => .sseAndMmx
  | .fwait => do
  | .fxsave _ _ | .fxrstor _ _ => .x87
  | .general => pure ()
  | .gf2p8affine _ v _ => .simd v.encoding
  | .gf2p8mulb v => .simd v.encoding
  | .horizontal _ v => v.unit Packed.encoding
  | .ldmxcsr _ | .stmxcsr _ => .simd .legacy
  | .loadSingles _ _ _ _ _ => .simd .vex
  | .maskmovq => do
  | .maskmovq _ _ _ _ => .maskmovq
  | .mmx => beginMmx
  | .mmx _ _ => .mmx
  | .mmxMove i => i.unit
  | .move _ | .exchange _ | .stack _ | .arithmetic _ | .shift _ | .bitOps _ | .branch _ | .far _
  | .movq2dq _ _ | .movdq2q _ _ => .sseAndMmx
  | .opmask _ => .simd .evex
  | .pack _ _ v | .unpck _ _ v => v.unit Packed.encoding
  | .packed _ _ v | .fmaPacked _ _ _ v | .fmaAlternating _ _ _ v => .simd v.encoding
  | .packed _ v => .simd v.encoding
  | .pcmpeq _ v | .pcmpgt _ v => v.unit Packed.encoding
  | .pcmpstr encoding _ _ _ => .simd encoding
  | .phminposuw encoding _ _ => .simd encoding
  | .psadbw v => v.unit Unmasked.encoding
  | .pshufb v | .palignr v _ => v.unit Packed.encoding
  | .ptest form _ _ => .simd form.encoding
  | .scalar _ _ v => .simd v.encoding
  | .scalar _ _ v | .sqrtScalar _ v | .fmaScalar _ _ _ v => .simd v.encoding
  | .sha _ _ _ => .simd .legacy
  | .sha512msg _ _ _ | .sha512rnds2 _ _ _ | .sm3 _ _ _ _ => .simd .vex
  | .shift _ _ v | .pmadd _ v => v.unit Packed.encoding
  | .shiftBytes _ v _ => v.embed.unit Unary.encoding
  | .shiftImm _ _ v _ => v.embed.unit Unary.encoding
  | .shuffle _ v _ => v.unit Unary.encoding
  | .shufp _ v _ | .vshuf _ v _ | .vpermil _ v | .vperm _ _ v | .vpmultishiftqb v | .valign _ v _
  | .simd encoding | .simdDistinct encoding false => requireSimd encoding
  | .simdCompare i => i.unit
  | .simdConvert i => i.unit
  | .simdDistinct encoding true => do
  | .simdFloat i => i.unit
  | .simdInt i => i.unit
  | .simdMath i => i.unit
  | .simdMove i => i.unit
  | .simdShuffle i => i.unit
  | .slidingSum _ v _ => .simd v.encoding
  | .sqrtPacked _ v => .simd v.encoding
  | .sseAndMmx => do
  | .sseAndMmxIf choice => do
  | .state i => i.unit
  | .string _ | .port _ | .flag _ | .segment _ | .cache _ | .system _ | .privileged _ | .wait _
  | .toGpr _ _ _ _ _ src => .simd src.encoding
  | .tsx _ | .cet _ | .uintr _ | .vmx _ | .svm _ | .confidential _ => .general
  | .unary _ _ v => v.unit Unary.encoding
  | .unaryPacked _ _ v => .simd v.encoding
  | .unaryScalar _ _ v | .binaryScalar _ _ v => .simd v.encoding
  | .vblendm _ v => .simd v.encoding
  | .vbmac _ v => .simd v.encoding
  | .vbroadcast _ v => .simd v.encoding
  | .vbroadcast32x2 _ _ _ _ _ | .vexpand _ _ _ _ _ => .simd .evex
  | .vbroadcastBlock _ _ form _ _ => .simd form.encoding
  | .vcompress _ v => .simd v.encoding
  | .vcvt2ps2phx v => .simd v.encoding
  | .vcvthf82ph v => .simd v.encoding
  | .vcvtne2ps2bf16 v | .halfPairToFp8 _ _ v | .biasedToFp8 _ _ v => .simd v.encoding
  | .vcvtneps2bf16 v | .halfToFp8 _ _ v => .simd v.encoding
  | .vcvtph2ps v => .simd v.encoding
  | .vcvtps2ph v _ => .simd v.encoding
  | .vec v => .simd (encoding v)
  | .vexMxcsr => do
  | .vgather _ _ _ dst src _ => .simdDistinct .evex (dst == src.index)
  | .vgatherVex _ _ _ dst src mask =>
  | .vldmxcsr _ | .vstmxcsr _ => .vexMxcsr
  | .vpcmp _ _ _ | .vp2intersect _ _ _ _ _ => .simd .evex
  | .vpconflict _ v => .simd v.encoding
  | .vperm2 _ _ _ _ _ => .simd .vex
  | .vpshufbitqmb _ | .vpbroadcastGpr _ _ _ _ _
  | .vpternlog _ v _ => .simd v.encoding
  | .vtest _ _ _ _ => .simd .vex
  | .vzeroupper | .vzeroall => .simd .vex
  | .x87 .fwait => .fwait
  | .x87 => do
  | .x87 _ => .x87
  | .xcr => requireXsave
  | .xgetbv | .xsetbv => .xcr
  | .xsave => do
  | .xsave _ _ _ | .xrstor _ _ _ => .xsave
  | _ => .mmx
  | amx
  | fwait
  | general
  | i => .simd i.shape.encoding
  | maskmovq
  | mmx
  | simd (encoding : Encoding)
  | simdDistinct (encoding : Encoding) (repeated : Bool)
  | sseAndMmx
  | sseAndMmxIf (choice : Choice)
  | vexMxcsr
  | x87
  | xcr
  | xsave
-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-! ## The unit of each instruction -/
/-! The registers that each instruction uses beyond the general ones. The operating system must
/-- Fault if the registers are disabled. MMX then takes over the x87 registers. SDM 3A 2.5. -/
@[expose] public section
def Crypto.unit : Crypto → ExecUnit
def ExecUnit.enter : ExecUnit → Sem Unit
def Instr.unit : Instr → ExecUnit
def MmxMove.unit : MmxMove → ExecUnit
def Operands.sharesDst (v : Operands) : Bool := v.left == v.dst || v.right.names v.dst
def OrMmx.unit {α : Type} (encoding : α → Encoding) : OrMmx α → ExecUnit
def requireXsave : Sem Unit := do udIf (!(← regs).cr4.osxsave)
def SimdCompare.unit : SimdCompare → ExecUnit
def SimdConvert.unit : SimdConvert → ExecUnit
def SimdFloat.unit : SimdFloat → ExecUnit
def SimdInt.unit : SimdInt → ExecUnit
def SimdMath.unit : SimdMath → ExecUnit
def SimdMove.unit : SimdMove → ExecUnit
def SimdShuffle.unit : SimdShuffle → ExecUnit
def StateInstr.unit : StateInstr → ExecUnit
end Insn
end X86
have enabled them. -/
inductive ExecUnit
module
namespace Insn
namespace X86
open Insn
open Sem
public import X86.Insn.Simd.MmxOperand
public import X86.Insn.Simd.SimdMove
public import X86.Syntax.Instr
