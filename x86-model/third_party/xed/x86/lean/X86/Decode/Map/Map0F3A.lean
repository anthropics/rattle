-- Copyright (c) 2016 Intel Corporation
-- Copyright (c) 2019 Intel Corporation
-- Copyright (c) 2020 Intel Corporation
-- Copyright (c) 2021 Intel Corporation
-- Copyright (c) 2022 Intel Corporation
-- Copyright (c) 2023 Intel Corporation
-- Copyright (c) 2024 Intel Corporation
--
--   Licensed under the Apache License, Version 2.0 (the "License");
--   you may not use this file except in compliance with the License.
--   You may obtain a copy of the License at
--
--       http://www.apache.org/licenses/LICENSE-2.0
--
--   Unless required by applicable law or agreed to in writing, software
--   distributed under the License is distributed on an "AS IS" BASIS,
--   WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
--   See the License for the specific language governing permissions and
--   limitations under the License.
-- Modified by Anthropic, 2026-12-13
module

public import X86.Decode.Line
public import X86.Decode.SimdField

/-! Opcodes after 0F 3A. SDM 2D Table A-5.

Modified from the data files of Intel XED, Copyright (c) 2016-2024 Intel Corporation (NOTICE). -/

@[expose] public section
namespace X86.Decode
open Insn DecodeM Field

def row0F3A0x : List Line :=
  [vector .p66 0x0F3A00 [vex256 [.avx2] .w1, evex256Up [] .w1 (.full 8)] do  -- VPERMQ
     return .simdShuffle (.shuffle .vpermq (← orMmx (unary vecSource)) (← imm8)),
   -- APM 4 lists only the forms of VPERMQ and VPERMPD with W set.
   lenient .vpermqWithoutW <| given [.amd] <| vector .p66 0x0F3A00  -- VPERMQ
       [vex256 [.avx2] .w0] do
     return .simdShuffle (.shuffle .vpermq (← orMmx (unary vecSource)) (← imm8)),
   vector .p66 0x0F3A01 [vex256 [.avx2] .w1, evex256Up [] .w1 (.full 8)] do  -- VPERMPD
     return .simdShuffle (.shuffle .vpermpd (← orMmx (unary vecSource)) (← imm8)),
   lenient .vpermqWithoutW <| given [.amd] <| vector .p66 0x0F3A01  -- VPERMPD
       [vex256 [.avx2] .w0] do
     return .simdShuffle (.shuffle .vpermpd (← orMmx (unary vecSource)) (← imm8)),
   vector .p66 0x0F3A02 [vex [.avx2] .w0] do  -- VPBLENDD
     return .simdShuffle (.blend .b32 (← packed invalid) (← imm8)),
   vector .p66 0x0F3A03 [evex32] do  -- VALIGND
     return .simdShuffle (.valign .b32 (← packed vecSource) (← imm8)),
   vector .p66 0x0F3A03 [evex64] do  -- VALIGNQ
     return .simdShuffle (.valign .b64 (← packed vecSource) (← imm8)),
   vector .p66 0x0F3A04 [vex [.avx] .w0, evex32] do  -- VPERMILPS
     return .simdShuffle (.shuffle .vpermilps (← orMmx (unary vecSource)) (← imm8)),
   vector .p66 0x0F3A05 [vex [.avx] .w0, evex64] do  -- VPERMILPD
     return .simdShuffle (.shuffle .vpermilpd (← orMmx (unary vecSource)) (← imm8)),
   vector .p66 0x0F3A06 [vex256 [.avx] .w0] do  -- VPERM2F128
     return .simdShuffle (.vperm2 .float (← vecReg) (← vvvvVec) (← vecMem) (← imm8)),
   given [.only64] <| vector .np 0x0F3A07 [evex512 [.amxAvx512] .w0 .fullMem] do  -- TCVTROWPS2PHH
     let src ← evexTileRm
     return .amx (.rowToVector (.tcvtrowps2 .half .high) (← vecReg) src (← rowInImm)),
   given [.only64] <| vector .p66 0x0F3A07 [evex512 [.amxAvx512] .w0 .fullMem] do  -- TILEMOVROW
     let src ← evexTileRm
     return .amx (.rowToVector .tilemovrow (← vecReg) src (← rowInImm)),
   given [.only64] <| vector .pF3 0x0F3A07 [evex512 [.amxAvx512] .w0 .fullMem] do  -- TCVTROWD2PS
     let src ← evexTileRm
     return .amx (.rowToVector .tcvtrowd2ps (← vecReg) src (← rowInImm)),
   given [.only64] <| vector .pF2 0x0F3A07  -- TCVTROWPS2BF16H
       [evex512 [.amxAvx512] .w0 .fullMem] do
     let src ← evexTileRm
     return .amx (.rowToVector (.tcvtrowps2 .bfloat16 .high) (← vecReg) src (← rowInImm)),
   vector .np 0x0F3A08 [evex16] do  -- VRNDSCALEPH
     let v ← unary (floatSource sae)
     return .simdMath (.unaryPacked (.round (← grid .half)) .half v),
   vector .p66 0x0F3A08 [sse [.sse41], vexAvx, evex32] do  -- ROUNDPS VRNDSCALEPS
     let v ← unary (floatSource sae)
     return .simdMath (.unaryPacked (.round (← grid .single)) .single v),
   bfloat16Op .pF2 0x0F3A08 do  -- VRNDSCALEBF16
     let v ← unary (floatSource sae)
     return .simdMath (.unaryPacked (.round (← grid .bfloat16)) .bfloat16 v),
   vector .p66 0x0F3A09 [sse [.sse41], vexAvx, evex64] do  -- ROUNDPD VRNDSCALEPD
     let v ← unary (floatSource sae)
     return .simdMath (.unaryPacked (.round (← grid .double)) .double v),
   vector .np 0x0F3A0A [evexScalar16] do  -- VRNDSCALESH
     let v ← scalar (floatScalar sae)
     return .simdMath (.unaryScalar (.round (← grid .half)) .half v),
   vector .p66 0x0F3A0A [sse [.sse41], vexAvx, evexScalar32] do  -- ROUNDSS VRNDSCALESS
     let v ← scalar (floatScalar sae)
     return .simdMath (.unaryScalar (.round (← grid .single)) .single v),
   vector .p66 0x0F3A0B [sse [.sse41], vexAvx, evexScalar64] do  -- ROUNDSD VRNDSCALESD
     let v ← scalar (floatScalar sae)
     return .simdMath (.unaryScalar (.round (← grid .double)) .double v),
   vector .p66 0x0F3A0C [sse [.sse41], vexAvx] do  -- BLENDPS
     return .simdShuffle (.blend .single (← packed invalid) (← imm8)),
   vector .p66 0x0F3A0D [sse [.sse41], vexAvx] do  -- BLENDPD
     return .simdShuffle (.blend .double (← packed invalid) (← imm8)),
   vector .p66 0x0F3A0E [sinceSse41] do  -- PBLENDW
     return .simdShuffle (.blend .b16 (← packed invalid) (← imm8)),
   vector .p66 0x0F3A0F [sinceSsse3, evexBw] do  -- PALIGNR
     return .simdShuffle (.palignr (← orMmx (packed vecMem)) (← imm8))]

def row0F3A1x : List Line :=
  [vector .p66 0x0F3A14 [sse [.sse41], vexAvx128, evex128 [.avx512bw] .wig (.bytes 1)] do  -- PEXTRB
     return .simdMove (.pextr (← encoding) .b8 (← gprMem) (← vecReg) (← imm8)),
   vector .p66 0x0F3A15 [sse [.sse41], vexAvx128, evex128 [.avx512bw] .wig (.bytes 2)] do  -- PEXTRW
     return .simdMove (.pextr (← encoding) .b16 (← gprMem) (← vecReg) (← imm8)),
   -- AMD may reject VEX.W outside 64-bit mode. APM 4 VPEXTRD and VPEXTRQ differ on this.
   lenient .laneMoveWithW <| given [.amd, .not64] <| vector .p66 0x0F3A16  -- VPEXTRD
       [vex128 [.avx] .w1] do
     return .simdMove (.pextr (← encoding) .b32 (← gprMem) (← vecReg) (← imm8)),
   given [.w .size32] <| vector .p66 0x0F3A16  -- PEXTRD
       [sse [.sse41], vexAvx128, evex128 [.avx512dq] .wig (.bytes 4)] do
     return .simdMove (.pextr (← encoding) .b32 (← gprMem) (← vecReg) (← imm8)),
   given [.w .size64] <| vector .p66 0x0F3A16  -- PEXTRQ
       [sse [.sse41], vexAvx128, evex128 [.avx512dq] .wig (.bytes 8)] do
     return .simdMove (.pextr (← encoding) .b64 (← gprMem) (← vecReg) (← imm8)),
   vector .p66 0x0F3A17 [sse [.sse41], vexAvx128, evex128 [] .wig (.bytes 4)] do  -- EXTRACTPS
     return .simdMove (.extractps (← encoding) (← gprMem) (← vecReg) (← imm8)),
   vector .p66 0x0F3A18 [evex256Up [] .w0 (.bytes 16)] do  -- VINSERTF32X4
     return .simdMove (.vinsert .single .v128 (← packed vecMem) (← imm8)),
   vector .p66 0x0F3A18  -- VINSERTF128 VINSERTF64X2
       [vex256 [.avx] .w0, evex256Up [.avx512dq] .w1 (.bytes 16)] do
     return .simdMove (.vinsert .double .v128 (← packed vecMem) (← imm8)),
   vector .p66 0x0F3A19 [evex256Up [] .w0 (.bytes 16)] do  -- VEXTRACTF32X4
     return .simdMove (.vextract .single .v128 (← vecDest) (← imm8)),
   vector .p66 0x0F3A19  -- VEXTRACTF128 VEXTRACTF64X2
       [vex256 [.avx] .w0, evex256Up [.avx512dq] .w1 (.bytes 16)] do
     return .simdMove (.vextract .double .v128 (← vecDest) (← imm8)),
   vector .p66 0x0F3A1A [evex512 [.avx512dq] .w0 (.bytes 32)] do  -- VINSERTF32X8
     return .simdMove (.vinsert .single .v256 (← packed vecMem) (← imm8)),
   vector .p66 0x0F3A1A [evex512 [] .w1 (.bytes 32)] do  -- VINSERTF64X4
     return .simdMove (.vinsert .double .v256 (← packed vecMem) (← imm8)),
   vector .p66 0x0F3A1B [evex512 [.avx512dq] .w0 (.bytes 32)] do  -- VEXTRACTF32X8
     return .simdMove (.vextract .single .v256 (← vecDest) (← imm8)),
   vector .p66 0x0F3A1B [evex512 [] .w1 (.bytes 32)] do  -- VEXTRACTF64X4
     return .simdMove (.vextract .double .v256 (← vecDest) (← imm8)),
   vector .p66 0x0F3A1D [vex [.f16c] .w0, evex [] .w0 .halfMem] do  -- VCVTPS2PH
     return .simdConvert (← convertToHalves),
   vector .p66 0x0F3A1E [evex32] do  -- VPCMPUD
     let v ← maskOperands vecSource
     return .simdCompare (.vpcmp (← unsignedPredicate) .b32 v),
   vector .p66 0x0F3A1E [evex64] do  -- VPCMPUQ
     let v ← maskOperands vecSource
     return .simdCompare (.vpcmp (← unsignedPredicate) .b64 v),
   vector .p66 0x0F3A1F [evex32] do  -- VPCMPD
     let v ← maskOperands vecSource
     return .simdCompare (.vpcmp (← signedPredicate) .b32 v),
   vector .p66 0x0F3A1F [evex64] do  -- VPCMPQ
     let v ← maskOperands vecSource
     return .simdCompare (.vpcmp (← signedPredicate) .b64 v)]

def row0F3A2x : List Line :=
  [vector .p66 0x0F3A20 [sse [.sse41], vexAvx128, evex128 [.avx512bw] .wig (.bytes 1)] do  -- PINSRB
     return .simdMove (.pinsr .b8 (← mergeInto gprMem) (← imm8)),
   vector .p66 0x0F3A21 [sse [.sse41], vexAvx128, evex128 [] .w0 (.bytes 4)] do  -- INSERTPS
     let v ← mergeInto vecMem
     let control ← imm8
     return .simdMove (.insertps v (control.slice 6 2) (control.slice 4 2) (control.slice 0 4)),
   -- AMD may also reject VEX.W here, as for VPEXTRD.
   lenient .laneMoveWithW <| given [.amd, .not64] <| vector .p66 0x0F3A22  -- VPINSRD
       [vex128 [.avx] .w1] do
     return .simdMove (.pinsr .b32 (← mergeInto gprMem) (← imm8)),
   given [.w .size32] <| vector .p66 0x0F3A22  -- PINSRD
       [sse [.sse41], vexAvx128, evex128 [.avx512dq] .wig (.bytes 4)] do
     return .simdMove (.pinsr .b32 (← mergeInto gprMem) (← imm8)),
   given [.w .size64] <| vector .p66 0x0F3A22  -- PINSRQ
       [sse [.sse41], vexAvx128, evex128 [.avx512dq] .wig (.bytes 8)] do
     return .simdMove (.pinsr .b64 (← mergeInto gprMem) (← imm8)),
   vector .p66 0x0F3A23 [evex256Up [] .w0 (.full 4)] do  -- VSHUFF32X4
     return .simdShuffle (.vshuf .single (← packed vecSource) (← imm8)),
   vector .p66 0x0F3A23 [evex256Up [] .w1 (.full 8)] do  -- VSHUFF64X2
     return .simdShuffle (.vshuf .double (← packed vecSource) (← imm8)),
   vector .p66 0x0F3A25 [evex32] do  -- VPTERNLOGD
     return .simdInt (.vpternlog .b32 (← packed vecSource) (← imm8)),
   vector .p66 0x0F3A25 [evex64] do  -- VPTERNLOGQ
     return .simdInt (.vpternlog .b64 (← packed vecSource) (← imm8)),
   vector .np 0x0F3A26 [evex16] do  -- VGETMANTPH
     let v ← unary (floatSource sae)
     return .simdMath (.unaryPacked (← getmantOp) .half v),
   vector .p66 0x0F3A26 [evex32] do  -- VGETMANTPS
     let v ← unary (floatSource sae)
     return .simdMath (.unaryPacked (← getmantOp) .single v),
   vector .p66 0x0F3A26 [evex64] do  -- VGETMANTPD
     let v ← unary (floatSource sae)
     return .simdMath (.unaryPacked (← getmantOp) .double v),
   bfloat16Op .pF2 0x0F3A26 do  -- VGETMANTBF16
     let v ← unary (floatSource sae)
     return .simdMath (.unaryPacked (← getmantOp) .bfloat16 v),
   vector .np 0x0F3A27 [evexScalar16] do  -- VGETMANTSH
     let v ← scalar (floatScalar sae)
     return .simdMath (.unaryScalar (← getmantOp) .half v),
   vector .p66 0x0F3A27 [evexScalar32] do  -- VGETMANTSS
     let v ← scalar (floatScalar sae)
     return .simdMath (.unaryScalar (← getmantOp) .single v),
   vector .p66 0x0F3A27 [evexScalar64] do  -- VGETMANTSD
     let v ← scalar (floatScalar sae)
     return .simdMath (.unaryScalar (← getmantOp) .double v)]

def row0F3A3x : List Line :=
  [vector .p66 0x0F3A30 [vex128 [.avx512dq] .w0] do  -- KSHIFTRB
     return .opmask (.kshift .right .b8 (← maskReg) (← maskRm) (← imm8)),
   vector .p66 0x0F3A30 [vex128 [.avx512f] .w1] do  -- KSHIFTRW
     return .opmask (.kshift .right .b16 (← maskReg) (← maskRm) (← imm8)),
   vector .p66 0x0F3A31 [vex128 [.avx512bw] .w0] do  -- KSHIFTRD
     return .opmask (.kshift .right .b32 (← maskReg) (← maskRm) (← imm8)),
   vector .p66 0x0F3A31 [vex128 [.avx512bw] .w1] do  -- KSHIFTRQ
     return .opmask (.kshift .right .b64 (← maskReg) (← maskRm) (← imm8)),
   vector .p66 0x0F3A32 [vex128 [.avx512dq] .w0] do  -- KSHIFTLB
     return .opmask (.kshift .left .b8 (← maskReg) (← maskRm) (← imm8)),
   vector .p66 0x0F3A32 [vex128 [.avx512f] .w1] do  -- KSHIFTLW
     return .opmask (.kshift .left .b16 (← maskReg) (← maskRm) (← imm8)),
   vector .p66 0x0F3A33 [vex128 [.avx512bw] .w0] do  -- KSHIFTLD
     return .opmask (.kshift .left .b32 (← maskReg) (← maskRm) (← imm8)),
   vector .p66 0x0F3A33 [vex128 [.avx512bw] .w1] do  -- KSHIFTLQ
     return .opmask (.kshift .left .b64 (← maskReg) (← maskRm) (← imm8)),
   vector .p66 0x0F3A38 [evex256Up [] .w0 (.bytes 16)] do  -- VINSERTI32X4
     return .simdMove (.vinsert .b32 .v128 (← packed vecMem) (← imm8)),
   vector .p66 0x0F3A38  -- VINSERTI128 VINSERTI64X2
       [vex256 [.avx2] .w0, evex256Up [.avx512dq] .w1 (.bytes 16)] do
     return .simdMove (.vinsert .b64 .v128 (← packed vecMem) (← imm8)),
   vector .p66 0x0F3A39 [evex256Up [] .w0 (.bytes 16)] do  -- VEXTRACTI32X4
     return .simdMove (.vextract .b32 .v128 (← vecDest) (← imm8)),
   vector .p66 0x0F3A39  -- VEXTRACTI128 VEXTRACTI64X2
       [vex256 [.avx2] .w0, evex256Up [.avx512dq] .w1 (.bytes 16)] do
