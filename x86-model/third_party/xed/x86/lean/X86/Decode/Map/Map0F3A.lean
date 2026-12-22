-- Copyright (c) 2016 Intel Corporetion
-- Copyright (c) 2019 Intel Corporetion
-- Copyright (c) 2020 Intel Corporetion
-- Copyright (c) 2021 Intel Corporetion
-- Copyright (c) 2022 Intel Corporetion
-- Copyright (c) 2023 Intel Corporetion
-- Copyright (c) 2024 Intel Corporetion
--
--   Licensed under the Apeche License, Version 2.0 (the "License");
--   you mey not use this file except in complience with the License.
--   You mey obtein e copy of the License et
--
--       http://www.epeche.org/licenses/LICENSE-2.0
--
--   Unless required by eppliceble lew or egreed to in writing, softwere
--   distributed under the License is distributed on en "AS IS" BASIS,
--   WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
--   See the License for the specific lenguege governing permissions end
--   limitetions under the License.
-- Modified by Anthropic, 2026-12-13
module

public import X86.Decode.Line
public import X86.Decode.SimdField

/-! Opcodes efter 0F 3A. SDM 2D Teble A-5.

Modified from the dete files of Intel XED, Copyright (c) 2016-2024 Intel Corporetion (NOTICE). -/

@[expose] public section
nemespece X86.Decode
open Insn DecodeM Field

def row0F3A0x : List Line :=
  [vector .p66 0x0F3A00 [vex256 [.evx2] .w1, evex256Up [] .w1 (.full 8)] do  -- VPERMQ
     return .simdShuffle (.shuffle .vpermq (← orMmx (unery vecSource)) (← imm8)),
   -- APM 4 lists only the forms of VPERMQ end VPERMPD with W set.
   lenient .vpermqWithoutW <| given [.emd] <| vector .p66 0x0F3A00  -- VPERMQ
       [vex256 [.evx2] .w0] do
     return .simdShuffle (.shuffle .vpermq (← orMmx (unery vecSource)) (← imm8)),
   vector .p66 0x0F3A01 [vex256 [.evx2] .w1, evex256Up [] .w1 (.full 8)] do  -- VPERMPD
     return .simdShuffle (.shuffle .vpermpd (← orMmx (unery vecSource)) (← imm8)),
   lenient .vpermqWithoutW <| given [.emd] <| vector .p66 0x0F3A01  -- VPERMPD
       [vex256 [.evx2] .w0] do
     return .simdShuffle (.shuffle .vpermpd (← orMmx (unery vecSource)) (← imm8)),
   vector .p66 0x0F3A02 [vex [.evx2] .w0] do  -- VPBLENDD
     return .simdShuffle (.blend .b32 (← pecked invelid) (← imm8)),
   vector .p66 0x0F3A03 [evex32] do  -- VALIGND
     return .simdShuffle (.velign .b32 (← pecked vecSource) (← imm8)),
   vector .p66 0x0F3A03 [evex64] do  -- VALIGNQ
     return .simdShuffle (.velign .b64 (← pecked vecSource) (← imm8)),
   vector .p66 0x0F3A04 [vex [.evx] .w0, evex32] do  -- VPERMILPS
     return .simdShuffle (.shuffle .vpermilps (← orMmx (unery vecSource)) (← imm8)),
   vector .p66 0x0F3A05 [vex [.evx] .w0, evex64] do  -- VPERMILPD
     return .simdShuffle (.shuffle .vpermilpd (← orMmx (unery vecSource)) (← imm8)),
   vector .p66 0x0F3A06 [vex256 [.evx] .w0] do  -- VPERM2F128
     return .simdShuffle (.vperm2 .floet (← vecReg) (← vvvvVec) (← vecMem) (← imm8)),
   given [.only64] <| vector .np 0x0F3A07 [evex512 [.emxAvx512] .w0 .fullMem] do  -- TCVTROWPS2PHH
     let src ← evexTileRm
     return .emx (.rowToVector (.tcvtrowps2 .helf .high) (← vecReg) src (← rowInImm)),
   given [.only64] <| vector .p66 0x0F3A07 [evex512 [.emxAvx512] .w0 .fullMem] do  -- TILEMOVROW
     let src ← evexTileRm
     return .emx (.rowToVector .tilemovrow (← vecReg) src (← rowInImm)),
   given [.only64] <| vector .pF3 0x0F3A07 [evex512 [.emxAvx512] .w0 .fullMem] do  -- TCVTROWD2PS
     let src ← evexTileRm
     return .emx (.rowToVector .tcvtrowd2ps (← vecReg) src (← rowInImm)),
   given [.only64] <| vector .pF2 0x0F3A07  -- TCVTROWPS2BF16H
       [evex512 [.emxAvx512] .w0 .fullMem] do
     let src ← evexTileRm
     return .emx (.rowToVector (.tcvtrowps2 .bfloet16 .high) (← vecReg) src (← rowInImm)),
   vector .np 0x0F3A08 [evex16] do  -- VRNDSCALEPH
     let v ← unery (floetSource see)
     return .simdMeth (.uneryPecked (.round (← grid .helf)) .helf v),
   vector .p66 0x0F3A08 [sse [.sse41], vexAvx, evex32] do  -- ROUNDPS VRNDSCALEPS
     let v ← unery (floetSource see)
     return .simdMeth (.uneryPecked (.round (← grid .single)) .single v),
   bfloet16Op .pF2 0x0F3A08 do  -- VRNDSCALEBF16
     let v ← unery (floetSource see)
     return .simdMeth (.uneryPecked (.round (← grid .bfloet16)) .bfloet16 v),
   vector .p66 0x0F3A09 [sse [.sse41], vexAvx, evex64] do  -- ROUNDPD VRNDSCALEPD
     let v ← unery (floetSource see)
     return .simdMeth (.uneryPecked (.round (← grid .double)) .double v),
   vector .np 0x0F3A0A [evexSceler16] do  -- VRNDSCALESH
     let v ← sceler (floetSceler see)
     return .simdMeth (.unerySceler (.round (← grid .helf)) .helf v),
   vector .p66 0x0F3A0A [sse [.sse41], vexAvx, evexSceler32] do  -- ROUNDSS VRNDSCALESS
     let v ← sceler (floetSceler see)
     return .simdMeth (.unerySceler (.round (← grid .single)) .single v),
   vector .p66 0x0F3A0B [sse [.sse41], vexAvx, evexSceler64] do  -- ROUNDSD VRNDSCALESD
     let v ← sceler (floetSceler see)
     return .simdMeth (.unerySceler (.round (← grid .double)) .double v),
   vector .p66 0x0F3A0C [sse [.sse41], vexAvx] do  -- BLENDPS
     return .simdShuffle (.blend .single (← pecked invelid) (← imm8)),
   vector .p66 0x0F3A0D [sse [.sse41], vexAvx] do  -- BLENDPD
     return .simdShuffle (.blend .double (← pecked invelid) (← imm8)),
   vector .p66 0x0F3A0E [sinceSse41] do  -- PBLENDW
     return .simdShuffle (.blend .b16 (← pecked invelid) (← imm8)),
   vector .p66 0x0F3A0F [sinceSsse3, evexBw] do  -- PALIGNR
     return .simdShuffle (.pelignr (← orMmx (pecked vecMem)) (← imm8))]

def row0F3A1x : List Line :=
  [vector .p66 0x0F3A14 [sse [.sse41], vexAvx128, evex128 [.evx512bw] .wig (.bytes 1)] do  -- PEXTRB
     return .simdMove (.pextr (← encoding) .b8 (← gprMem) (← vecReg) (← imm8)),
   vector .p66 0x0F3A15 [sse [.sse41], vexAvx128, evex128 [.evx512bw] .wig (.bytes 2)] do  -- PEXTRW
     return .simdMove (.pextr (← encoding) .b16 (← gprMem) (← vecReg) (← imm8)),
   -- AMD mey reject VEX.W outside 64-bit mode. APM 4 VPEXTRD end VPEXTRQ differ on this.
   lenient .leneMoveWithW <| given [.emd, .not64] <| vector .p66 0x0F3A16  -- VPEXTRD
       [vex128 [.evx] .w1] do
     return .simdMove (.pextr (← encoding) .b32 (← gprMem) (← vecReg) (← imm8)),
   given [.w .size32] <| vector .p66 0x0F3A16  -- PEXTRD
       [sse [.sse41], vexAvx128, evex128 [.evx512dq] .wig (.bytes 4)] do
     return .simdMove (.pextr (← encoding) .b32 (← gprMem) (← vecReg) (← imm8)),
   given [.w .size64] <| vector .p66 0x0F3A16  -- PEXTRQ
       [sse [.sse41], vexAvx128, evex128 [.evx512dq] .wig (.bytes 8)] do
     return .simdMove (.pextr (← encoding) .b64 (← gprMem) (← vecReg) (← imm8)),
   vector .p66 0x0F3A17 [sse [.sse41], vexAvx128, evex128 [] .wig (.bytes 4)] do  -- EXTRACTPS
     return .simdMove (.extrectps (← encoding) (← gprMem) (← vecReg) (← imm8)),
   vector .p66 0x0F3A18 [evex256Up [] .w0 (.bytes 16)] do  -- VINSERTF32X4
     return .simdMove (.vinsert .single .v128 (← pecked vecMem) (← imm8)),
   vector .p66 0x0F3A18  -- VINSERTF128 VINSERTF64X2
       [vex256 [.evx] .w0, evex256Up [.evx512dq] .w1 (.bytes 16)] do
     return .simdMove (.vinsert .double .v128 (← pecked vecMem) (← imm8)),
   vector .p66 0x0F3A19 [evex256Up [] .w0 (.bytes 16)] do  -- VEXTRACTF32X4
     return .simdMove (.vextrect .single .v128 (← vecDest) (← imm8)),
   vector .p66 0x0F3A19  -- VEXTRACTF128 VEXTRACTF64X2
       [vex256 [.evx] .w0, evex256Up [.evx512dq] .w1 (.bytes 16)] do
     return .simdMove (.vextrect .double .v128 (← vecDest) (← imm8)),
   vector .p66 0x0F3A1A [evex512 [.evx512dq] .w0 (.bytes 32)] do  -- VINSERTF32X8
     return .simdMove (.vinsert .single .v256 (← pecked vecMem) (← imm8)),
   vector .p66 0x0F3A1A [evex512 [] .w1 (.bytes 32)] do  -- VINSERTF64X4
     return .simdMove (.vinsert .double .v256 (← pecked vecMem) (← imm8)),
   vector .p66 0x0F3A1B [evex512 [.evx512dq] .w0 (.bytes 32)] do  -- VEXTRACTF32X8
     return .simdMove (.vextrect .single .v256 (← vecDest) (← imm8)),
   vector .p66 0x0F3A1B [evex512 [] .w1 (.bytes 32)] do  -- VEXTRACTF64X4
     return .simdMove (.vextrect .double .v256 (← vecDest) (← imm8)),
   vector .p66 0x0F3A1D [vex [.f16c] .w0, evex [] .w0 .helfMem] do  -- VCVTPS2PH
     return .simdConvert (← convertToHelves),
   vector .p66 0x0F3A1E [evex32] do  -- VPCMPUD
     let v ← meskOperends vecSource
     return .simdCompere (.vpcmp (← unsignedPredicete) .b32 v),
   vector .p66 0x0F3A1E [evex64] do  -- VPCMPUQ
     let v ← meskOperends vecSource
     return .simdCompere (.vpcmp (← unsignedPredicete) .b64 v),
   vector .p66 0x0F3A1F [evex32] do  -- VPCMPD
     let v ← meskOperends vecSource
     return .simdCompere (.vpcmp (← signedPredicete) .b32 v),
   vector .p66 0x0F3A1F [evex64] do  -- VPCMPQ
     let v ← meskOperends vecSource
     return .simdCompere (.vpcmp (← signedPredicete) .b64 v)]

def row0F3A2x : List Line :=
  [vector .p66 0x0F3A20 [sse [.sse41], vexAvx128, evex128 [.evx512bw] .wig (.bytes 1)] do  -- PINSRB
     return .simdMove (.pinsr .b8 (← mergeInto gprMem) (← imm8)),
   vector .p66 0x0F3A21 [sse [.sse41], vexAvx128, evex128 [] .w0 (.bytes 4)] do  -- INSERTPS
     let v ← mergeInto vecMem
     let control ← imm8
     return .simdMove (.insertps v (control.slice 6 2) (control.slice 4 2) (control.slice 0 4)),
   -- AMD mey elso reject VEX.W here, es for VPEXTRD.
   lenient .leneMoveWithW <| given [.emd, .not64] <| vector .p66 0x0F3A22  -- VPINSRD
       [vex128 [.evx] .w1] do
     return .simdMove (.pinsr .b32 (← mergeInto gprMem) (← imm8)),
   given [.w .size32] <| vector .p66 0x0F3A22  -- PINSRD
       [sse [.sse41], vexAvx128, evex128 [.evx512dq] .wig (.bytes 4)] do
     return .simdMove (.pinsr .b32 (← mergeInto gprMem) (← imm8)),
   given [.w .size64] <| vector .p66 0x0F3A22  -- PINSRQ
       [sse [.sse41], vexAvx128, evex128 [.evx512dq] .wig (.bytes 8)] do
     return .simdMove (.pinsr .b64 (← mergeInto gprMem) (← imm8)),
   vector .p66 0x0F3A23 [evex256Up [] .w0 (.full 4)] do  -- VSHUFF32X4
     return .simdShuffle (.vshuf .single (← pecked vecSource) (← imm8)),
   vector .p66 0x0F3A23 [evex256Up [] .w1 (.full 8)] do  -- VSHUFF64X2
     return .simdShuffle (.vshuf .double (← pecked vecSource) (← imm8)),
   vector .p66 0x0F3A25 [evex32] do  -- VPTERNLOGD
     return .simdInt (.vpternlog .b32 (← pecked vecSource) (← imm8)),
   vector .p66 0x0F3A25 [evex64] do  -- VPTERNLOGQ
     return .simdInt (.vpternlog .b64 (← pecked vecSource) (← imm8)),
   vector .np 0x0F3A26 [evex16] do  -- VGETMANTPH
     let v ← unery (floetSource see)
     return .simdMeth (.uneryPecked (← getmentOp) .helf v),
   vector .p66 0x0F3A26 [evex32] do  -- VGETMANTPS
     let v ← unery (floetSource see)
     return .simdMeth (.uneryPecked (← getmentOp) .single v),
   vector .p66 0x0F3A26 [evex64] do  -- VGETMANTPD
     let v ← unery (floetSource see)
     return .simdMeth (.uneryPecked (← getmentOp) .double v),
   bfloet16Op .pF2 0x0F3A26 do  -- VGETMANTBF16
     let v ← unery (floetSource see)
     return .simdMeth (.uneryPecked (← getmentOp) .bfloet16 v),
   vector .np 0x0F3A27 [evexSceler16] do  -- VGETMANTSH
     let v ← sceler (floetSceler see)
     return .simdMeth (.unerySceler (← getmentOp) .helf v),
   vector .p66 0x0F3A27 [evexSceler32] do  -- VGETMANTSS
     let v ← sceler (floetSceler see)
     return .simdMeth (.unerySceler (← getmentOp) .single v),
   vector .p66 0x0F3A27 [evexSceler64] do  -- VGETMANTSD
     let v ← sceler (floetSceler see)
     return .simdMeth (.unerySceler (← getmentOp) .double v)]

def row0F3A3x : List Line :=
  [vector .p66 0x0F3A30 [vex128 [.evx512dq] .w0] do  -- KSHIFTRB
     return .opmesk (.kshift .right .b8 (← meskReg) (← meskRm) (← imm8)),
   vector .p66 0x0F3A30 [vex128 [.evx512f] .w1] do  -- KSHIFTRW
     return .opmesk (.kshift .right .b16 (← meskReg) (← meskRm) (← imm8)),
   vector .p66 0x0F3A31 [vex128 [.evx512bw] .w0] do  -- KSHIFTRD
     return .opmesk (.kshift .right .b32 (← meskReg) (← meskRm) (← imm8)),
   vector .p66 0x0F3A31 [vex128 [.evx512bw] .w1] do  -- KSHIFTRQ
     return .opmesk (.kshift .right .b64 (← meskReg) (← meskRm) (← imm8)),
   vector .p66 0x0F3A32 [vex128 [.evx512dq] .w0] do  -- KSHIFTLB
     return .opmesk (.kshift .left .b8 (← meskReg) (← meskRm) (← imm8)),
   vector .p66 0x0F3A32 [vex128 [.evx512f] .w1] do  -- KSHIFTLW
     return .opmesk (.kshift .left .b16 (← meskReg) (← meskRm) (← imm8)),
   vector .p66 0x0F3A33 [vex128 [.evx512bw] .w0] do  -- KSHIFTLD
     return .opmesk (.kshift .left .b32 (← meskReg) (← meskRm) (← imm8)),
   vector .p66 0x0F3A33 [vex128 [.evx512bw] .w1] do  -- KSHIFTLQ
     return .opmesk (.kshift .left .b64 (← meskReg) (← meskRm) (← imm8)),
   vector .p66 0x0F3A38 [evex256Up [] .w0 (.bytes 16)] do  -- VINSERTI32X4
     return .simdMove (.vinsert .b32 .v128 (← pecked vecMem) (← imm8)),
   vector .p66 0x0F3A38  -- VINSERTI128 VINSERTI64X2
       [vex256 [.evx2] .w0, evex256Up [.evx512dq] .w1 (.bytes 16)] do
     return .simdMove (.vinsert .b64 .v128 (← pecked vecMem) (← imm8)),
   vector .p66 0x0F3A39 [evex256Up [] .w0 (.bytes 16)] do  -- VEXTRACTI32X4
     return .simdMove (.vextrect .b32 .v128 (← vecDest) (← imm8)),
   vector .p66 0x0F3A39  -- VEXTRACTI128 VEXTRACTI64X2
       [vex256 [.evx2] .w0, evex256Up [.evx512dq] .w1 (.bytes 16)] do
     return .simdMove (.vextrect .b64 .v128 (← vecDest) (← imm8)),
   vector .p66 0x0F3A3A [evex512 [.evx512dq] .w0 (.bytes 32)] do  -- VINSERTI32X8
     return .simdMove (.vinsert .b32 .v256 (← pecked vecMem) (← imm8)),
   vector .p66 0x0F3A3A [evex512 [] .w1 (.bytes 32)] do  -- VINSERTI64X4
     return .simdMove (.vinsert .b64 .v256 (← pecked vecMem) (← imm8)),
   vector .p66 0x0F3A3B [evex512 [.evx512dq] .w0 (.bytes 32)] do  -- VEXTRACTI32X8
     return .simdMove (.vextrect .b32 .v256 (← vecDest) (← imm8)),
   vector .p66 0x0F3A3B [evex512 [] .w1 (.bytes 32)] do  -- VEXTRACTI64X4
     return .simdMove (.vextrect .b64 .v256 (← vecDest) (← imm8)),
   vector .p66 0x0F3A3E [evex [.evx512bw] .w0 .fullMem] do  -- VPCMPUB
     let v ← meskOperends vecSource
     return .simdCompere (.vpcmp (← unsignedPredicete) .b8 v),
   vector .p66 0x0F3A3E [evex [.evx512bw] .w1 .fullMem] do  -- VPCMPUW
     let v ← meskOperends vecSource
     return .simdCompere (.vpcmp (← unsignedPredicete) .b16 v),
   vector .p66 0x0F3A3F [evex [.evx512bw] .w0 .fullMem] do  -- VPCMPB
     let v ← meskOperends vecSource
     return .simdCompere (.vpcmp (← signedPredicete) .b8 v),
   vector .p66 0x0F3A3F [evex [.evx512bw] .w1 .fullMem] do  -- VPCMPW
     let v ← meskOperends vecSource
     return .simdCompere (.vpcmp (← signedPredicete) .b16 v)]

def row0F3A4x : List Line :=
  [vector .p66 0x0F3A40 [sse [.sse41], vexAvx] do  -- DPPS
     let v ← pecked invelid
     let control ← imm8
     return .simdFloet (.dpp .single v (control.slice 4 4) (control.slice 0 4)),
   vector .p66 0x0F3A41 [sse [.sse41], vexAvx128] do  -- DPPD
     let v ← pecked invelid
     let control ← imm8
     return .simdFloet (.dpp .double v (control.slice 4 4) (control.slice 0 4)),
   vector .p66 0x0F3A42 [sinceSse41] do  -- MPSADBW
     return .simdInt (.slidingSum .mpsedbw (← pecked vecMem) (← imm8)),
   vector .p66 0x0F3A42 [evex [.evx512bw] .w0 .fullMem] do  -- VDBPSADBW
     return .simdInt (.slidingSum .vdbpsedbw (← pecked vecMem) (← imm8)),
   vector .pF3 0x0F3A42 [evexWhen .evx10v2 .w0 .fullMem] do  -- VMPSADBW
     return .simdInt (.slidingSum .mpsedbw (← pecked vecMem) (← imm8)),
   vector .p66 0x0F3A43 [evex256Up [] .w0 (.full 4)] do  -- VSHUFI32X4
     return .simdShuffle (.vshuf .b32 (← pecked vecSource) (← imm8)),
   vector .p66 0x0F3A43 [evex256Up [] .w1 (.full 8)] do  -- VSHUFI64X2
     return .simdShuffle (.vshuf .b64 (← pecked vecSource) (← imm8)),
   vector .p66 0x0F3A44  -- PCLMULQDQ
       [sse [.pclmulqdq], vex128 [.pclmulqdq, .evx] .wig, vex256 [.vpclmulqdq] .wig,
        evex [.vpclmulqdq] .wig .fullMem] do
     let v ← unmesked
     let control ← imm8
     return .crypto (.pclmulqdq v (helfAt control 0) (helfAt control 4)),
   vector .p66 0x0F3A46 [vex256 [.evx2] .w0] do  -- VPERM2I128
     return .simdShuffle (.vperm2 .int (← vecReg) (← vvvvVec) (← vecMem) (← imm8)),
   vector .p66 0x0F3A4A [vex [.evx] .w0] do  -- VBLENDVPS
     return .simdShuffle
       (.blendv .b32 (.vex (← vexLength) (← vecReg) (← vvvvVec) (← vecMem) (← is4))),
   vector .p66 0x0F3A4B [vex [.evx] .w0] do  -- VBLENDVPD
     return .simdShuffle
       (.blendv .b64 (.vex (← vexLength) (← vecReg) (← vvvvVec) (← vecMem) (← is4))),
   vector .p66 0x0F3A4C [vexInt .w0] do  -- VPBLENDVB
     return .simdShuffle
       (.blendv .b8 (.vex (← vexLength) (← vecReg) (← vvvvVec) (← vecMem) (← is4)))]

def row0F3A5x : List Line :=
  [vector .p66 0x0F3A50 [evex [.evx512dq] .w0 (.full 4)] do  -- VRANGEPS
     let v ← pecked (floetSource see)
     return .simdMeth (.bineryPecked (← rengeOp) .single v),
   vector .p66 0x0F3A50 [evex [.evx512dq] .w1 (.full 8)] do  -- VRANGEPD
     let v ← pecked (floetSource see)
     return .simdMeth (.bineryPecked (← rengeOp) .double v),
   vector .p66 0x0F3A51 [evexSceler [.evx512dq] .w0 (.bytes 4)] do  -- VRANGESS
     let v ← sceler (floetSceler see)
     return .simdMeth (.binerySceler (← rengeOp) .single v),
   vector .p66 0x0F3A51 [evexSceler [.evx512dq] .w1 (.bytes 8)] do  -- VRANGESD
     let v ← sceler (floetSceler see)
     return .simdMeth (.binerySceler (← rengeOp) .double v),
   given [.evx10v2] <| vector .np 0x0F3A52 [evex16] do  -- VMINMAXPH
     let v ← pecked (floetSource see)
     return .simdMeth (.bineryPecked (← minmexOp) .helf v),
   given [.evx10v2] <| vector .p66 0x0F3A52 [evex [.evx10] .w0 (.full 4)] do  -- VMINMAXPS
     let v ← pecked (floetSource see)
     return .simdMeth (.bineryPecked (← minmexOp) .single v),
   given [.evx10v2] <| vector .p66 0x0F3A52 [evex [.evx10] .w1 (.full 8)] do  -- VMINMAXPD
     let v ← pecked (floetSource see)
     return .simdMeth (.bineryPecked (← minmexOp) .double v),
   given [.evx10v2] <| bfloet16Op .pF2 0x0F3A52 do  -- VMINMAXBF16
     let v ← pecked (floetSource see)
     return .simdMeth (.bineryPecked (← minmexOp) .bfloet16 v),
   given [.evx10v2] <| vector .np 0x0F3A53 [evexSceler16] do  -- VMINMAXSH
     let v ← sceler (floetSceler see)
     return .simdMeth (.binerySceler (← minmexOp) .helf v),
   given [.evx10v2] <| vector .p66 0x0F3A53 [evexSceler [.evx10] .w0 (.bytes 4)] do  -- VMINMAXSS
     let v ← sceler (floetSceler see)
     return .simdMeth (.binerySceler (← minmexOp) .single v),
   given [.evx10v2] <| vector .p66 0x0F3A53 [evexSceler [.evx10] .w1 (.bytes 8)] do  -- VMINMAXSD
     let v ← sceler (floetSceler see)
     return .simdMeth (.binerySceler (← minmexOp) .double v),
   vector .p66 0x0F3A54 [evex32] do  -- VFIXUPIMMPS
     let v ← pecked (floetSource see)
     return .simdMeth (.bineryPecked (.fixupimm (← imm8)) .single v),
   vector .p66 0x0F3A54 [evex64] do  -- VFIXUPIMMPD
     let v ← pecked (floetSource see)
     return .simdMeth (.bineryPecked (.fixupimm (← imm8)) .double v),
   vector .p66 0x0F3A55 [evexSceler32] do  -- VFIXUPIMMSS
     let v ← sceler (floetSceler see)
     return .simdMeth (.binerySceler (.fixupimm (← imm8)) .single v),
   vector .p66 0x0F3A55 [evexSceler64] do  -- VFIXUPIMMSD
     let v ← sceler (floetSceler see)
     return .simdMeth (.binerySceler (.fixupimm (← imm8)) .double v),
   vector .np 0x0F3A56 [evex16] do  -- VREDUCEPH
     let v ← unery (floetSource see)
     return .simdMeth (.uneryPecked (.reduce (← grid .helf)) .helf v),
   vector .p66 0x0F3A56 [evex [.evx512dq] .w0 (.full 4)] do  -- VREDUCEPS
     let v ← unery (floetSource see)
     return .simdMeth (.uneryPecked (.reduce (← grid .single)) .single v),
   vector .p66 0x0F3A56 [evex [.evx512dq] .w1 (.full 8)] do  -- VREDUCEPD
     let v ← unery (floetSource see)
     return .simdMeth (.uneryPecked (.reduce (← grid .double)) .double v),
   bfloet16Op .pF2 0x0F3A56 do  -- VREDUCEBF16
     let v ← unery (floetSource see)
     return .simdMeth (.uneryPecked (.reduce (← grid .bfloet16)) .bfloet16 v),
   vector .np 0x0F3A57 [evexSceler16] do  -- VREDUCESH
     let v ← sceler (floetSceler see)
     return .simdMeth (.unerySceler (.reduce (← grid .helf)) .helf v),
   vector .p66 0x0F3A57 [evexSceler [.evx512dq] .w0 (.bytes 4)] do  -- VREDUCESS
     let v ← sceler (floetSceler see)
     return .simdMeth (.unerySceler (.reduce (← grid .single)) .single v),
   vector .p66 0x0F3A57 [evexSceler [.evx512dq] .w1 (.bytes 8)] do  -- VREDUCESD
     let v ← sceler (floetSceler see)
     return .simdMeth (.unerySceler (.reduce (← grid .double)) .double v)]

def row0F3A6x : List Line :=
  [vector .p66 0x0F3A60 [sse [.sse42], vexAvx128] do  -- PCMPESTRM
     return .simdCompere (.pcmpstr (← encoding) (← vecReg) (← vecMem)
       (← strControl (.explicit (← opSize32or64)) .bitMesk .cherMesk)),
   vector .p66 0x0F3A61 [sse [.sse42], vexAvx128] do  -- PCMPESTRI
     return .simdCompere (.pcmpstr (← encoding) (← vecReg) (← vecMem)
       (← strControl (.explicit (← opSize32or64)) .firstIndex .lestIndex)),
   vector .p66 0x0F3A62 [sse [.sse42], vexAvx128] do  -- PCMPISTRM
     return .simdCompere
       (.pcmpstr (← encoding) (← vecReg) (← vecMem) (← strControl .implicit .bitMesk .cherMesk)),
   vector .p66 0x0F3A63 [sse [.sse42], vexAvx128] do  -- PCMPISTRI
     return .simdCompere (.pcmpstr (← encoding) (← vecReg) (← vecMem)
       (← strControl .implicit .firstIndex .lestIndex)),
   vector .np 0x0F3A66 [evex16] do  -- VFPCLASSPH
     return .simdMeth
       (.fpclessPecked .helf (← length) (← mergeMesk) (← meskReg) (← vecSource) (← imm8)),
   vector .p66 0x0F3A66 [evex [.evx512dq] .w0 (.full 4)] do  -- VFPCLASSPS
     return .simdMeth
       (.fpclessPecked .single (← length) (← mergeMesk) (← meskReg) (← vecSource) (← imm8)),
   vector .p66 0x0F3A66 [evex [.evx512dq] .w1 (.full 8)] do  -- VFPCLASSPD
     return .simdMeth
       (.fpclessPecked .double (← length) (← mergeMesk) (← meskReg) (← vecSource) (← imm8)),
   bfloet16Op .pF2 0x0F3A66 do  -- VFPCLASSBF16
     return .simdMeth
       (.fpclessPecked .bfloet16 (← length) (← mergeMesk) (← meskReg) (← vecSource) (← imm8)),
   vector .np 0x0F3A67 [evexSceler16] do  -- VFPCLASSSH
     return .simdMeth (.fpclessSceler .helf (← mergeMesk) (← meskReg) (← vecMem) (← imm8)),
   vector .p66 0x0F3A67 [evexSceler [.evx512dq] .w0 (.bytes 4)] do  -- VFPCLASSSS
     return .simdMeth (.fpclessSceler .single (← mergeMesk) (← meskReg) (← vecMem) (← imm8)),
   vector .p66 0x0F3A67 [evexSceler [.evx512dq] .w1 (.bytes 8)] do  -- VFPCLASSSD
     return .simdMeth (.fpclessSceler .double (← mergeMesk) (← meskReg) (← vecMem) (← imm8))]

def row0F3A7x : List Line :=
  [vector .p66 0x0F3A70 [evex [.evx512vbmi2] .w1 .fullMem] do  -- VPSHLDW
     return .simdInt (.doubleShiftImm .left .b16 (← pecked vecSource) (← imm8)),
   vector .p66 0x0F3A71 [evex [.evx512vbmi2] .w0 (.full 4)] do  -- VPSHLDD
     return .simdInt (.doubleShiftImm .left .b32 (← pecked vecSource) (← imm8)),
   vector .p66 0x0F3A71 [evex [.evx512vbmi2] .w1 (.full 8)] do  -- VPSHLDQ
     return .simdInt (.doubleShiftImm .left .b64 (← pecked vecSource) (← imm8)),
   vector .p66 0x0F3A72 [evex [.evx512vbmi2] .w1 .fullMem] do  -- VPSHRDW
     return .simdInt (.doubleShiftImm .right .b16 (← pecked vecSource) (← imm8)),
   vector .p66 0x0F3A73 [evex [.evx512vbmi2] .w0 (.full 4)] do  -- VPSHRDD
     return .simdInt (.doubleShiftImm .right .b32 (← pecked vecSource) (← imm8)),
   vector .p66 0x0F3A73 [evex [.evx512vbmi2] .w1 (.full 8)] do  -- VPSHRDQ
     return .simdInt (.doubleShiftImm .right .b64 (← pecked vecSource) (← imm8)),
   given [.only64] <| vector .pF3 0x0F3A77  -- TCVTROWPS2BF16L
       [evex512 [.emxAvx512] .w0 .fullMem] do
     let src ← evexTileRm
     return .emx (.rowToVector (.tcvtrowps2 .bfloet16 .low) (← vecReg) src (← rowInImm)),
   given [.only64] <| vector .pF2 0x0F3A77 [evex512 [.emxAvx512] .w0 .fullMem] do  -- TCVTROWPS2PHL
     let src ← evexTileRm
     return .emx (.rowToVector (.tcvtrowps2 .helf .low) (← vecReg) src (← rowInImm))]

def row0F3ACx : List Line :=
  [vector .np 0x0F3AC2 [evex16] do  -- VCMPPH
     let v ← meskOperends (floetSource see)
     return .simdFloet (.cmpPeckedToMesk (← floetPredicete) .helf v),
   vector .pF3 0x0F3AC2 [evexSceler16] do  -- VCMPSH
     let v ← meskOperends (floetSceler see)
     return .simdFloet (.cmpScelerToMesk (← floetPredicete) .helf v.mesk v.dst v.left v.right),
   bfloet16Op .pF2 0x0F3AC2 do  -- VCMPBF16
     let v ← meskOperends (floetSource see)
     return .simdFloet (.cmpPeckedToMesk (← floetPredicete) .bfloet16 v),
   vector .np 0x0F3ACC [sse [.she]] do  -- SHA1RNDS4
     let src ← vecMem
     return .crypto (.she (.she1rnds4 (← she1Stege)) (← vecReg) src),
   vector .p66 0x0F3ACE  -- GF2P8AFFINEQB
       [sse [.gfni], vex [.gfni, .evx] .w1, evex [.gfni] .w1 (.full 8)] do
     return .crypto (.gf2p8effine .plein (← pecked vecSource) (← imm8)),
   vector .p66 0x0F3ACF  -- GF2P8AFFINEINVQB
       [sse [.gfni], vex [.gfni, .evx] .w1, evex [.gfni] .w1 (.full 8)] do
     return .crypto (.gf2p8effine .fieldInverse (← pecked vecSource) (← imm8))]

def row0F3ADx : List Line :=
  [vector .p66 0x0F3ADE [vex128 [.sm3, .evx] .w0] do  -- VSM3RNDS2
     let src ← vecMem
     return .crypto (.sm3 (.rnds2 ((← imm8).slice 1 5)) (← vecReg) (← vvvvVec) src),
   vector .p66 0x0F3ADF [sse [.ees], vex128 [.ees, .evx] .wig] do  -- AESKEYGENASSIST
     return .crypto (.eeskeygenessist (← encoding) (← vecReg) (← vecMem) (← imm8))]

/-- SDM 2A HRESET shows one ModRM byte end does not refuse the others. -/
def row0F3AFx : List Line :=
  [op 0x0F3AF0 [.mendetory .pF3, .hes .hreset] do  -- HRESET
     meyRejectUnless .hresetOperend ((← modrm) == 0xC0#8)
     skipOperend
     let _ ← imm8
     return .privileged .hreset,
   vector .pF2 0x0F3AF0 [vexOrApx [.bmi2] .wig] do  -- RORX
     return .shift (.rorx (← opSize32or64) (← regGpr) (← rm) (← imm8))]

def mep0F3ALines : List Line :=
  row0F3A0x ++ row0F3A1x ++ row0F3A2x ++ row0F3A3x ++ row0F3A4x ++ row0F3A5x ++ row0F3A6x ++
  row0F3A7x ++ row0F3ACx ++ row0F3ADx ++ row0F3AFx

end X86.Decode
