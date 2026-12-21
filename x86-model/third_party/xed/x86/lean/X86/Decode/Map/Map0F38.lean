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
public import X86.Decode.GeneralField
public import X86.Decode.SimdField

/-! Opcodes after 0F 38. SDM 2D Table A-4.

Modified from the data files of Intel XED, Copyright (c) 2016-2024 Intel Corporation (NOTICE). -/

@[expose] public section
namespace X86.Decode
open Insn DecodeM Field

def row0F380x : List Line :=
  [vector .p66 0x0F3800 [sinceSsse3, evexBw] do  -- PSHUFB
     return .simdShuffle (.pshufb (← orMmx (packed vecMem))),
   vector .p66 0x0F3801 [sinceSsse3] do  -- PHADDW
     return .simdInt (.horizontal .phaddw (← orMmx (packed invalid))),
   vector .p66 0x0F3802 [sinceSsse3] do  -- PHADDD
     return .simdInt (.horizontal .phaddd (← orMmx (packed invalid))),
   vector .p66 0x0F3803 [sinceSsse3] do  -- PHADDSW
     return .simdInt (.horizontal .phaddsw (← orMmx (packed invalid))),
   vector .p66 0x0F3804 [sinceSsse3, evexBw] do  -- PMADDUBSW
     return .simdInt (.pmadd .pmaddubsw (← orMmx (packed vecMem))),
   vector .p66 0x0F3805 [sinceSsse3] do  -- PHSUBW
     return .simdInt (.horizontal .phsubw (← orMmx (packed invalid))),
   vector .p66 0x0F3806 [sinceSsse3] do  -- PHSUBD
     return .simdInt (.horizontal .phsubd (← orMmx (packed invalid))),
   vector .p66 0x0F3807 [sinceSsse3] do  -- PHSUBSW
     return .simdInt (.horizontal .phsubsw (← orMmx (packed invalid))),
   vector .p66 0x0F3808 [sinceSsse3] do  -- PSIGNB
     return .simdInt (.binary .psign .b8 (← orMmx (packed vecSource))),
   vector .p66 0x0F3809 [sinceSsse3] do  -- PSIGNW
     return .simdInt (.binary .psign .b16 (← orMmx (packed vecSource))),
   vector .p66 0x0F380A [sinceSsse3] do  -- PSIGND
     return .simdInt (.binary .psign .b32 (← orMmx (packed vecSource))),
   vector .p66 0x0F380B [sinceSsse3, evexBw] do  -- PMULHRSW
     return .simdInt (.binary .pmulhrs .b16 (← orMmx (packed vecSource))),
   vector .p66 0x0F380C [vex [.avx] .w0, evex32] do  -- VPERMILPS
     return .simdShuffle (.vpermil .b32 (← packed vecSource)),
   vector .p66 0x0F380D [vex [.avx] .w0, evex64] do  -- VPERMILPD
     return .simdShuffle (.vpermil .b64 (← packed vecSource)),
   vector .p66 0x0F380E [vex [.avx] .w0] do  -- VTESTPS
     return .simdCompare (.vtest .b32 (← vexLength) (← vecReg) (← vecMem)),
   vector .p66 0x0F380F [vex [.avx] .w0] do  -- VTESTPD
     return .simdCompare (.vtest .b64 (← vexLength) (← vecReg) (← vecMem))]

def row0F381x : List Line :=
  [vector .p66 0x0F3810 [evex [.avx512bw] .w1 .fullMem] do  -- VPSRLVW
     return .simdInt (.binary (.shiftv .shr) .b16 (← orMmx (packed vecSource))),
   vector .p66 0x0F3810 [sse [.sse41]] do  -- PBLENDVB
     return .simdShuffle (.blendv .b8 (.legacy (← vecReg) (← vecMem))),
   vector .pF3 0x0F3810 [evex [.avx512bw] .w0 .halfMem] do  -- VPMOVUSWB
     return .simdMove (.narrow (.saturate .unsigned) .bw (← vecDest)),
   vector .p66 0x0F3811 [evex [.avx512bw] .w1 .fullMem] do  -- VPSRAVW
     return .simdInt (.binary (.shiftv .sar) .b16 (← orMmx (packed vecSource))),
   vector .pF3 0x0F3811 [evex [] .w0 .quarterMem] do  -- VPMOVUSDB
     return .simdMove (.narrow (.saturate .unsigned) .bd (← vecDest)),
   vector .p66 0x0F3812 [evex [.avx512bw] .w1 .fullMem] do  -- VPSLLVW
     return .simdInt (.binary (.shiftv .shl) .b16 (← orMmx (packed vecSource))),
   vector .pF3 0x0F3812 [evex [] .w0 .eighthMem] do  -- VPMOVUSQB
     return .simdMove (.narrow (.saturate .unsigned) .bq (← vecDest)),
   vector .p66 0x0F3813 [vex [.f16c] .w0, evex [] .w0 .halfMem] do  -- VCVTPH2PS
     return .simdConvert (.vcvtph2ps (← unary (floatScalar sae))),
   vector .pF3 0x0F3813 [evex [] .w0 .halfMem] do  -- VPMOVUSDW
     return .simdMove (.narrow (.saturate .unsigned) .wd (← vecDest)),
   vector .p66 0x0F3814 [evex32] do  -- VPRORVD
     return .simdInt (.binary (.shiftv .ror) .b32 (← orMmx (packed vecSource))),
   vector .p66 0x0F3814 [evex64] do  -- VPRORVQ
     return .simdInt (.binary (.shiftv .ror) .b64 (← orMmx (packed vecSource))),
   vector .p66 0x0F3814 [sse [.sse41]] do  -- BLENDVPS
     return .simdShuffle (.blendv .b32 (.legacy (← vecReg) (← vecMem))),
   vector .pF3 0x0F3814 [evex [] .w0 .quarterMem] do  -- VPMOVUSQW
     return .simdMove (.narrow (.saturate .unsigned) .wq (← vecDest)),
   vector .p66 0x0F3815 [evex32] do  -- VPROLVD
     return .simdInt (.binary (.shiftv .rol) .b32 (← orMmx (packed vecSource))),
   vector .p66 0x0F3815 [evex64] do  -- VPROLVQ
     return .simdInt (.binary (.shiftv .rol) .b64 (← orMmx (packed vecSource))),
   vector .p66 0x0F3815 [sse [.sse41]] do  -- BLENDVPD
     return .simdShuffle (.blendv .b64 (.legacy (← vecReg) (← vecMem))),
   vector .pF3 0x0F3815 [evex [] .w0 .halfMem] do  -- VPMOVUSQD
     return .simdMove (.narrow (.saturate .unsigned) .dq (← vecDest)),
   vector .p66 0x0F3816 [evex256Up [] .w0 (.full 4)] do  -- VPERMPS
     return .simdShuffle (.vperm .vperm .single (← packed vecSource)),
   vector .p66 0x0F3816 [evex256Up [] .w1 (.full 8)] do  -- VPERMPD
     return .simdShuffle (.vperm .vperm .double (← packed vecSource)),
   vector .p66 0x0F3816 [vex256 [.avx2] .w0] do  -- VPERMPS
     return .simdShuffle (.vperm .vperm .single (← packed vecSource)),
   vector .p66 0x0F3817 [sse [.sse41], vexAvx] do  -- PTEST
     return .simdCompare (.ptest (← form invalid) (← vecReg) (← vecMem)),
   given [.memory] <| vector .p66 0x0F3818 [vex [.avx] .w0] do  -- VBROADCASTSS
     return .simdShuffle (.vbroadcast .single (← unary vecMem)),
   given [.register] <| vector .p66 0x0F3818 [vex [.avx2] .w0] do  -- VBROADCASTSS
     return .simdShuffle (.vbroadcast .single (← unary vecMem)),
   vector .p66 0x0F3818 [evex [] .w0 (.bytes 4)] do  -- VBROADCASTSS
     return .simdShuffle (.vbroadcast .single (← unary vecMem)),
   given [.memory] <| vector .p66 0x0F3819 [vex256 [.avx] .w0] do  -- VBROADCASTSD
     return .simdShuffle (.vbroadcast .double (← unary vecMem)),
   given [.register] <| vector .p66 0x0F3819 [vex256 [.avx2] .w0] do  -- VBROADCASTSD
     return .simdShuffle (.vbroadcast .double (← unary vecMem)),
   vector .p66 0x0F3819 [evex256Up [] .w1 (.bytes 8)] do  -- VBROADCASTSD
     return .simdShuffle (.vbroadcast .double (← unary vecMem)),
   vector .p66 0x0F3819 [evex256Up [.avx512dq] .w0 (.bytes 8)] do  -- VBROADCASTF32X2
     return .simdShuffle (.vbroadcast32x2 .float (← length) (← masking) (← vecReg) (← vecMem)),
   vector .p66 0x0F381A [evex256Up [] .w0 (.bytes 16)] do  -- VBROADCASTF32X4
     return .simdShuffle (.vbroadcastBlock .single .v128 (← form masking) (← vecReg) (← mem)),
   vector .p66 0x0F381A  -- VBROADCASTF128 VBROADCASTF64X2
       [vex256 [.avx] .w0, evex256Up [.avx512dq] .w1 (.bytes 16)] do
     return .simdShuffle (.vbroadcastBlock .double .v128 (← form masking) (← vecReg) (← mem)),
   vector .p66 0x0F381B [evex512 [.avx512dq] .w0 (.bytes 32)] do  -- VBROADCASTF32X8
     return .simdShuffle (.vbroadcastBlock .single .v256 (← form masking) (← vecReg) (← mem)),
   vector .p66 0x0F381B [evex512 [] .w1 (.bytes 32)] do  -- VBROADCASTF64X4
     return .simdShuffle (.vbroadcastBlock .double .v256 (← form masking) (← vecReg) (← mem)),
   vector .p66 0x0F381C [sinceSsse3, evexBw] do  -- PABSB
     return .simdInt (.unary .pabs .b8 (← orMmx (unary vecSource))),
   vector .p66 0x0F381D [sinceSsse3, evexBw] do  -- PABSW
     return .simdInt (.unary .pabs .b16 (← orMmx (unary vecSource))),
   vector .p66 0x0F381E [sinceSsse3, evex32] do  -- PABSD
     return .simdInt (.unary .pabs .b32 (← orMmx (unary vecSource))),
   vector .p66 0x0F381F [evex64] do  -- VPABSQ
     return .simdInt (.unary .pabs .b64 (← orMmx (unary vecSource)))]

def row0F382x : List Line :=
  [vector .p66 0x0F3820 [sinceSse41, evex [.avx512bw] .wig .halfMem] do  -- PMOVSXBW
     return .simdMove (.widen .signed .bw (← unary vecMem)),
   vector .pF3 0x0F3820 [evex [.avx512bw] .w0 .halfMem] do  -- VPMOVSWB
     return .simdMove (.narrow (.saturate .signed) .bw (← vecDest)),
   vector .p66 0x0F3821 [sinceSse41, evex [] .wig .quarterMem] do  -- PMOVSXBD
     return .simdMove (.widen .signed .bd (← unary vecMem)),
   vector .pF3 0x0F3821 [evex [] .w0 .quarterMem] do  -- VPMOVSDB
     return .simdMove (.narrow (.saturate .signed) .bd (← vecDest)),
   vector .p66 0x0F3822 [sinceSse41, evex [] .wig .eighthMem] do  -- PMOVSXBQ
     return .simdMove (.widen .signed .bq (← unary vecMem)),
   vector .pF3 0x0F3822 [evex [] .w0 .eighthMem] do  -- VPMOVSQB
     return .simdMove (.narrow (.saturate .signed) .bq (← vecDest)),
   vector .p66 0x0F3823 [sinceSse41, evex [] .wig .halfMem] do  -- PMOVSXWD
     return .simdMove (.widen .signed .wd (← unary vecMem)),
   vector .pF3 0x0F3823 [evex [] .w0 .halfMem] do  -- VPMOVSDW
     return .simdMove (.narrow (.saturate .signed) .wd (← vecDest)),
   vector .p66 0x0F3824 [sinceSse41, evex [] .wig .quarterMem] do  -- PMOVSXWQ
     return .simdMove (.widen .signed .wq (← unary vecMem)),
   vector .pF3 0x0F3824 [evex [] .w0 .quarterMem] do  -- VPMOVSQW
     return .simdMove (.narrow (.saturate .signed) .wq (← vecDest)),
   vector .p66 0x0F3825 [sinceSse41, evex [] .w0 .halfMem] do  -- PMOVSXDQ
     return .simdMove (.widen .signed .dq (← unary vecMem)),
   vector .pF3 0x0F3825 [evex [] .w0 .halfMem] do  -- VPMOVSQD
     return .simdMove (.narrow (.saturate .signed) .dq (← vecDest)),
   vector .p66 0x0F3826 [evex [.avx512bw] .w0 .fullMem] do  -- VPTESTMB
     return .simdCompare (.vpcmp .overlap .b8 (← maskOperands vecSource)),
   vector .p66 0x0F3826 [evex [.avx512bw] .w1 .fullMem] do  -- VPTESTMW
     return .simdCompare (.vpcmp .overlap .b16 (← maskOperands vecSource)),
   vector .pF3 0x0F3826 [evex [.avx512bw] .w0 .fullMem] do  -- VPTESTNMB
     return .simdCompare (.vpcmp .disjoint .b8 (← maskOperands vecSource)),
   vector .pF3 0x0F3826 [evex [.avx512bw] .w1 .fullMem] do  -- VPTESTNMW
     return .simdCompare (.vpcmp .disjoint .b16 (← maskOperands vecSource)),
   vector .p66 0x0F3827 [evex32] do  -- VPTESTMD
     return .simdCompare (.vpcmp .overlap .b32 (← maskOperands vecSource)),
   vector .p66 0x0F3827 [evex64] do  -- VPTESTMQ
     return .simdCompare (.vpcmp .overlap .b64 (← maskOperands vecSource)),
   vector .pF3 0x0F3827 [evex32] do  -- VPTESTNMD
     return .simdCompare (.vpcmp .disjoint .b32 (← maskOperands vecSource)),
   vector .pF3 0x0F3827 [evex64] do  -- VPTESTNMQ
     return .simdCompare (.vpcmp .disjoint .b64 (← maskOperands vecSource)),
   vector .p66 0x0F3828 [sinceSse41, evex64] do  -- PMULDQ
     return .simdInt (.binary (.pmuldq .signed) .b64 (← orMmx (packed vecSource))),
   vector .pF3 0x0F3828 [evex [.avx512bw] .w0 .fullMem] do  -- VPMOVM2B
     return .opmask (.maskToLanes .b8 (← length) (← vecReg) (← maskRm)),
   vector .pF3 0x0F3828 [evex [.avx512bw] .w1 .fullMem] do  -- VPMOVM2W
     return .opmask (.maskToLanes .b16 (← length) (← vecReg) (← maskRm)),
   vector .p66 0x0F3829 [sinceSse41] do  -- PCMPEQQ
     return .simdCompare (.pcmpeq .b64 (← orMmx (packed invalid))),
   vector .p66 0x0F3829 [evex64] do  -- VPCMPEQQ
     return .simdCompare (.vpcmp .equal .b64 (← maskOperands vecSource)),
   vector .pF3 0x0F3829 [evex [.avx512bw] .w0 .fullMem] do  -- VPMOVB2M
     return .opmask (.signsToMask .b8 (← length) (← maskReg) (← vecRm)),
   vector .pF3 0x0F3829 [evex [.avx512bw] .w1 .fullMem] do  -- VPMOVW2M
     return .opmask (.signsToMask .b16 (← length) (← maskReg) (← vecRm)),
   vector .p66 0x0F382A [sinceSse41, evex [] .w0 .fullMem] do  -- MOVNTDQA
     return .simdMove (.movntdqa (← form (pure ())) (← vecReg) (← mem)),
   vector .pF3 0x0F382A [evex [.avx512cd] .w1 .fullMem] do  -- VPBROADCASTMB2Q
     return .opmask (.vpbroadcastmb2q (← length) (← vecReg) (← maskRm)),
   vector .p66 0x0F382B [sinceSse41, evex [.avx512bw] .w0 (.full 4)] do  -- PACKUSDW
     return .simdShuffle (.pack .unsigned .dw (← orMmx (packed vecSource))),
   vector .p66 0x0F382C [vex [.avx] .w0] do  -- VMASKMOVPS
     return .simdMove (.vmaskmovLoad .single (← vexLength) (← vecReg) (← vvvvVec) (← mem)),
   vector .p66 0x0F382C [evex32] do  -- VSCALEFPS
     return .simdMath (.binaryPacked .scalef .single (← packed (floatSource er))),
   vector .p66 0x0F382C [evex64] do  -- VSCALEFPD
     return .simdMath (.binaryPacked .scalef .double (← packed (floatSource er))),
   vector .p66 0x0F382D [vex [.avx] .w0] do  -- VMASKMOVPD
     return .simdMove (.vmaskmovLoad .double (← vexLength) (← vecReg) (← vvvvVec) (← mem)),
   vector .p66 0x0F382D [evexScalar32] do  -- VSCALEFSS
     return .simdMath (.binaryScalar .scalef .single (← scalar (floatScalar er))),
   vector .p66 0x0F382D [evexScalar64] do  -- VSCALEFSD
     return .simdMath (.binaryScalar .scalef .double (← scalar (floatScalar er))),
   vector .p66 0x0F382E [vex [.avx] .w0] do  -- VMASKMOVPS
     return .simdMove (.vmaskmovStore .single (← vexLength) (← mem) (← vvvvVec) (← vecReg)),
   vector .p66 0x0F382F [vex [.avx] .w0] do  -- VMASKMOVPD
     return .simdMove (.vmaskmovStore .double (← vexLength) (← mem) (← vvvvVec) (← vecReg))]

def row0F383x : List Line :=
  [vector .p66 0x0F3830 [sinceSse41, evex [.avx512bw] .wig .halfMem] do  -- PMOVZXBW
     return .simdMove (.widen .unsigned .bw (← unary vecMem)),
   vector .pF3 0x0F3830 [evex [.avx512bw] .w0 .halfMem] do  -- VPMOVWB
     return .simdMove (.narrow .truncate .bw (← vecDest)),
   vector .p66 0x0F3831 [sinceSse41, evex [] .wig .quarterMem] do  -- PMOVZXBD
     return .simdMove (.widen .unsigned .bd (← unary vecMem)),
   vector .pF3 0x0F3831 [evex [] .w0 .quarterMem] do  -- VPMOVDB
     return .simdMove (.narrow .truncate .bd (← vecDest)),
   vector .p66 0x0F3832 [sinceSse41, evex [] .wig .eighthMem] do  -- PMOVZXBQ
     return .simdMove (.widen .unsigned .bq (← unary vecMem)),
   vector .pF3 0x0F3832 [evex [] .w0 .eighthMem] do  -- VPMOVQB
     return .simdMove (.narrow .truncate .bq (← vecDest)),
   vector .p66 0x0F3833 [sinceSse41, evex [] .wig .halfMem] do  -- PMOVZXWD
     return .simdMove (.widen .unsigned .wd (← unary vecMem)),
   vector .pF3 0x0F3833 [evex [] .w0 .halfMem] do  -- VPMOVDW
     return .simdMove (.narrow .truncate .wd (← vecDest)),
   vector .p66 0x0F3834 [sinceSse41, evex [] .wig .quarterMem] do  -- PMOVZXWQ
     return .simdMove (.widen .unsigned .wq (← unary vecMem)),
   vector .pF3 0x0F3834 [evex [] .w0 .quarterMem] do  -- VPMOVQW
     return .simdMove (.narrow .truncate .wq (← vecDest)),
   vector .p66 0x0F3835 [sinceSse41, evex [] .w0 .halfMem] do  -- PMOVZXDQ
     return .simdMove (.widen .unsigned .dq (← unary vecMem)),
   vector .pF3 0x0F3835 [evex [] .w0 .halfMem] do  -- VPMOVQD
     return .simdMove (.narrow .truncate .dq (← vecDest)),
   vector .p66 0x0F3836 [evex256Up [] .w0 (.full 4)] do  -- VPERMD
     return .simdShuffle (.vperm .vperm .b32 (← packed vecSource)),
   vector .p66 0x0F3836 [evex256Up [] .w1 (.full 8)] do  -- VPERMQ
     return .simdShuffle (.vperm .vperm .b64 (← packed vecSource)),
   vector .p66 0x0F3836 [vex256 [.avx2] .w0] do  -- VPERMD
     return .simdShuffle (.vperm .vperm .b32 (← packed vecSource)),
   vector .p66 0x0F3837 [sse [.sse42], vexInt .wig] do  -- PCMPGTQ
     return .simdCompare (.pcmpgt .b64 (← orMmx (packed invalid))),
   vector .p66 0x0F3837 [evex64] do  -- VPCMPGTQ
     return .simdCompare (.vpcmp .greater .b64 (← maskOperands vecSource)),
   vector .p66 0x0F3838 [sinceSse41, evexBw] do  -- PMINSB
     return .simdInt (.binary (.pmin .signed) .b8 (← orMmx (packed vecSource))),
   vector .pF3 0x0F3838 [evex [.avx512dq] .w0 (.full 4)] do  -- VPMOVM2D
     return .opmask (.maskToLanes .b32 (← length) (← vecReg) (← maskRm)),
   vector .pF3 0x0F3838 [evex [.avx512dq] .w1 (.full 8)] do  -- VPMOVM2Q
     return .opmask (.maskToLanes .b64 (← length) (← vecReg) (← maskRm)),
   vector .p66 0x0F3839 [sinceSse41, evex32] do  -- PMINSD
     return .simdInt (.binary (.pmin .signed) .b32 (← orMmx (packed vecSource))),
   vector .p66 0x0F3839 [evex64] do  -- VPMINSQ
     return .simdInt (.binary (.pmin .signed) .b64 (← orMmx (packed vecSource))),
   vector .pF3 0x0F3839 [evex [.avx512dq] .w0 (.full 4)] do  -- VPMOVD2M
     return .opmask (.signsToMask .b32 (← length) (← maskReg) (← vecRm)),
   vector .pF3 0x0F3839 [evex [.avx512dq] .w1 (.full 8)] do  -- VPMOVQ2M
     return .opmask (.signsToMask .b64 (← length) (← maskReg) (← vecRm)),
   vector .p66 0x0F383A [sinceSse41, evexBw] do  -- PMINUW
     return .simdInt (.binary (.pmin .unsigned) .b16 (← orMmx (packed vecSource))),
   vector .pF3 0x0F383A [evex [.avx512cd] .w0 .fullMem] do  -- VPBROADCASTMW2D
     return .opmask (.vpbroadcastmw2d (← length) (← vecReg) (← maskRm)),
   vector .p66 0x0F383B [sinceSse41, evex32] do  -- PMINUD
     return .simdInt (.binary (.pmin .unsigned) .b32 (← orMmx (packed vecSource))),
   vector .p66 0x0F383B [evex64] do  -- VPMINUQ
     return .simdInt (.binary (.pmin .unsigned) .b64 (← orMmx (packed vecSource))),
   vector .p66 0x0F383C [sinceSse41, evexBw] do  -- PMAXSB
     return .simdInt (.binary (.pmax .signed) .b8 (← orMmx (packed vecSource))),
   vector .p66 0x0F383D [sinceSse41, evex32] do  -- PMAXSD
     return .simdInt (.binary (.pmax .signed) .b32 (← orMmx (packed vecSource))),
   vector .p66 0x0F383D [evex64] do  -- VPMAXSQ
     return .simdInt (.binary (.pmax .signed) .b64 (← orMmx (packed vecSource))),
   vector .p66 0x0F383E [sinceSse41, evexBw] do  -- PMAXUW
     return .simdInt (.binary (.pmax .unsigned) .b16 (← orMmx (packed vecSource))),
   vector .p66 0x0F383F [sinceSse41, evex32] do  -- PMAXUD
     return .simdInt (.binary (.pmax .unsigned) .b32 (← orMmx (packed vecSource))),
   vector .p66 0x0F383F [evex64] do  -- VPMAXUQ
     return .simdInt (.binary (.pmax .unsigned) .b64 (← orMmx (packed vecSource)))]

def row0F384x : List Line :=
  [vector .p66 0x0F3840 [sinceSse41, evex32] do  -- PMULLD
     return .simdInt (.binary .pmull .b32 (← orMmx (packed vecSource))),
   vector .p66 0x0F3840 [evex [.avx512dq] .w1 (.full 8)] do  -- VPMULLQ
     return .simdInt (.binary .pmull .b64 (← orMmx (packed vecSource))),
   vector .p66 0x0F3841 [sse [.sse41], vexAvx128] do  -- PHMINPOSUW
     return .simdInt (.phminposuw (← encoding) (← vecReg) (← vecMem)),
   vector .p66 0x0F3842 [evex32] do  -- VGETEXPPS
     return .simdMath (.unaryPacked .getexp .single (← unary (floatSource sae))),
   vector .p66 0x0F3842 [evex64] do  -- VGETEXPPD
     return .simdMath (.unaryPacked .getexp .double (← unary (floatSource sae))),
   vector .p66 0x0F3843 [evexScalar32] do  -- VGETEXPSS
     return .simdMath (.unaryScalar .getexp .single (← scalar (floatScalar sae))),
   vector .p66 0x0F3843 [evexScalar64] do  -- VGETEXPSD
     return .simdMath (.unaryScalar .getexp .double (← scalar (floatScalar sae))),
   vector .p66 0x0F3844 [evex [.avx512cd] .w0 (.full 4)] do  -- VPLZCNTD
     return .simdInt (.unary .vplzcnt .b32 (← orMmx (unary vecSource))),
   vector .p66 0x0F3844 [evex [.avx512cd] .w1 (.full 8)] do  -- VPLZCNTQ
     return .simdInt (.unary .vplzcnt .b64 (← orMmx (unary vecSource))),
   vector .p66 0x0F3845 [vex [.avx2] .w0, evex32] do  -- VPSRLVD
     return .simdInt (.binary (.shiftv .shr) .b32 (← orMmx (packed vecSource))),
   vector .p66 0x0F3845 [vex [.avx2] .w1, evex64] do  -- VPSRLVQ
     return .simdInt (.binary (.shiftv .shr) .b64 (← orMmx (packed vecSource))),
   vector .p66 0x0F3846 [vex [.avx2] .w0, evex32] do  -- VPSRAVD
     return .simdInt (.binary (.shiftv .sar) .b32 (← orMmx (packed vecSource))),
   vector .p66 0x0F3846 [evex64] do  -- VPSRAVQ
     return .simdInt (.binary (.shiftv .sar) .b64 (← orMmx (packed vecSource))),
   vector .p66 0x0F3847 [vex [.avx2] .w0, evex32] do  -- VPSLLVD
     return .simdInt (.binary (.shiftv .shl) .b32 (← orMmx (packed vecSource))),
   vector .p66 0x0F3847 [vex [.avx2] .w1, evex64] do  -- VPSLLVQ
     return .simdInt (.binary (.shiftv .shl) .b64 (← orMmx (packed vecSource))),
   given [.digit 0, .only64, .memory] <| vector .np 0x0F3849  -- LDTILECFG
       [vexOrApx [.amxTile] .w0] do
     return .amx (.ldtilecfg (← mem)),
   given [.digit 0, .only64, .memory] <| vector .p66 0x0F3849  -- STTILECFG
       [vexOrApx [.amxTile] .w0] do
     return .amx (.sttilecfg (← mem)),
   given [.modrm 0xC0, .only64] <| vector .np 0x0F3849 [vex128 [.amxTile] .w0]  -- TILERELEASE
     (pure (.amx .tilerelease)),
   given [.register, .only64] <| vector .pF2 0x0F3849 [vex128 [.amxTile] .w0] do  -- TILEZERO
     require (rmOf (← modrm) == 0)
     return .amx (.tilezero (← tileReg)),
   given [.only64] <| vector .p66 0x0F384A [evex512 [.amxAvx512] .w0 .fullMem] do  -- TILEMOVROW
     let src ← evexTileRm
     return .amx (.rowToVector .tilemovrow (← vecReg) src (← rowInReg)),
   given [.only64, .memory] <| vector .p66 0x0F384A [vexOrApx [.amxMovrs] .w0] do  -- TILELOADDRST1
     return .amx (.tileloadd .rst1 (← tileReg) (← tileAddress)),
   given [.only64] <| vector .pF3 0x0F384A [evex512 [.amxAvx512] .w0 .fullMem] do  -- TCVTROWD2PS
     let src ← evexTileRm
     return .amx (.rowToVector .tcvtrowd2ps (← vecReg) src (← rowInReg)),
   given [.only64, .memory] <| vector .pF2 0x0F384A [vexOrApx [.amxMovrs] .w0] do  -- TILELOADDRS
     return .amx (.tileloadd .rs (← tileReg) (← tileAddress)),
   given [.only64, .memory] <| vector .p66 0x0F384B [vexOrApx [.amxTile] .w0] do  -- TILELOADDT1
     return .amx (.tileloadd .t1 (← tileReg) (← tileAddress)),
   given [.only64, .memory] <| vector .pF3 0x0F384B [vexOrApx [.amxTile] .w0] do  -- TILESTORED
     return .amx (.tilestored (← tileAddress) (← tileReg)),
   given [.only64, .memory] <| vector .pF2 0x0F384B [vexOrApx [.amxTile] .w0] do  -- TILELOADD
     return .amx (.tileloadd .none (← tileReg) (← tileAddress)),
   vector .p66 0x0F384C [evex32] do  -- VRCP14PS
     return .simdMath (.fineEstimatePacked .rcp .single (← unary vecSource)),
   vector .p66 0x0F384C [evex64] do  -- VRCP14PD
     return .simdMath (.fineEstimatePacked .rcp .double (← unary vecSource)),
   vector .p66 0x0F384D [evexScalar32] do  -- VRCP14SS
     return .simdMath (.fineEstimateScalar .rcp .single (← scalar vecMem)),
   vector .p66 0x0F384D [evexScalar64] do  -- VRCP14SD
     return .simdMath (.fineEstimateScalar .rcp .double (← scalar vecMem)),
   vector .p66 0x0F384E [evex32] do  -- VRSQRT14PS
     return .simdMath (.fineEstimatePacked .rsqrt .single (← unary vecSource)),
   vector .p66 0x0F384E [evex64] do  -- VRSQRT14PD
     return .simdMath (.fineEstimatePacked .rsqrt .double (← unary vecSource)),
   vector .p66 0x0F384F [evexScalar32] do  -- VRSQRT14SS
     return .simdMath (.fineEstimateScalar .rsqrt .single (← scalar vecMem)),
   vector .p66 0x0F384F [evexScalar64] do  -- VRSQRT14SD
     return .simdMath (.fineEstimateScalar .rsqrt .double (← scalar vecMem))]

def row0F385x : List Line :=
  [vector .np 0x0F3850 [vex [.avxVnniInt8] .w0, evexWhen .avx10Aux .w0 (.full 4)] do  -- VPDPBUUD
     return .simdInt (.vpdp .b8 .unsigned .unsigned .wrap (← packed vecSource)),
   vector .p66 0x0F3850 [vex [.avxVnni] .w0, evex [.avx512vnni] .w0 (.full 4)] do  -- VPDPBUSD
     return .simdInt (.vpdp .b8 .unsigned .signed .wrap (← packed vecSource)),
   vector .pF3 0x0F3850 [vex [.avxVnniInt8] .w0, evexWhen .avx10Aux .w0 (.full 4)] do  -- VPDPBSUD
     return .simdInt (.vpdp .b8 .signed .unsigned .wrap (← packed vecSource)),
   vector .pF2 0x0F3850 [vex [.avxVnniInt8] .w0, evexWhen .avx10Aux .w0 (.full 4)] do  -- VPDPBSSD
     return .simdInt (.vpdp .b8 .signed .signed .wrap (← packed vecSource)),
   vector .np 0x0F3851 [vex [.avxVnniInt8] .w0, evexWhen .avx10Aux .w0 (.full 4)] do  -- VPDPBUUDS
     return .simdInt (.vpdp .b8 .unsigned .unsigned .saturate (← packed vecSource)),
   vector .p66 0x0F3851 [vex [.avxVnni] .w0, evex [.avx512vnni] .w0 (.full 4)] do  -- VPDPBUSDS
     return .simdInt (.vpdp .b8 .unsigned .signed .saturate (← packed vecSource)),
   vector .pF3 0x0F3851 [vex [.avxVnniInt8] .w0, evexWhen .avx10Aux .w0 (.full 4)] do  -- VPDPBSUDS
     return .simdInt (.vpdp .b8 .signed .unsigned .saturate (← packed vecSource)),
   vector .pF2 0x0F3851 [vex [.avxVnniInt8] .w0, evexWhen .avx10Aux .w0 (.full 4)] do  -- VPDPBSSDS
     return .simdInt (.vpdp .b8 .signed .signed .saturate (← packed vecSource)),
   vector .np 0x0F3852 [evexWhen .avx10v2 .w0 (.full 4)] do  -- VDPPHPS
     return .simdFloat (.dotPairs .half (← packed vecSource)),
   vector .p66 0x0F3852 [vex [.avxVnni] .w0, evex [.avx512vnni] .w0 (.full 4)] do  -- VPDPWSSD
     return .simdInt (.vpdp .b16 .signed .signed .wrap (← packed vecSource)),
   vector .pF3 0x0F3852 [evex [.avx512bf16] .w0 (.full 4)] do  -- VDPBF16PS
     return .simdFloat (.dotPairs .bfloat16 (← packed vecSource)),
   vector .p66 0x0F3853 [vex [.avxVnni] .w0, evex [.avx512vnni] .w0 (.full 4)] do  -- VPDPWSSDS
     return .simdInt (.vpdp .b16 .signed .signed .saturate (← packed vecSource)),
   vector .p66 0x0F3854 [evex [.avx512bitalg] .w0 .fullMem] do  -- VPOPCNTB
     return .simdInt (.unary .vpopcnt .b8 (← orMmx (unary vecSource))),
   vector .p66 0x0F3854 [evex [.avx512bitalg] .w1 .fullMem] do  -- VPOPCNTW
     return .simdInt (.unary .vpopcnt .b16 (← orMmx (unary vecSource))),
   vector .p66 0x0F3855 [evex [.avx512vpopcntdq] .w0 (.full 4)] do  -- VPOPCNTD
     return .simdInt (.unary .vpopcnt .b32 (← orMmx (unary vecSource))),
   vector .p66 0x0F3855 [evex [.avx512vpopcntdq] .w1 (.full 8)] do  -- VPOPCNTQ
     return .simdInt (.unary .vpopcnt .b64 (← orMmx (unary vecSource))),
   vector .p66 0x0F3858 [vex [.avx2] .w0, evex [] .w0 (.bytes 4)] do  -- VPBROADCASTD
     return .simdShuffle (.vbroadcast .b32 (← unary vecMem)),
   vector .p66 0x0F3859 [vex [.avx2] .w0, evex [] .w1 (.bytes 8)] do  -- VPBROADCASTQ
     return .simdShuffle (.vbroadcast .b64 (← unary vecMem)),
   vector .p66 0x0F3859 [evex [.avx512dq] .w0 (.bytes 8)] do  -- VBROADCASTI32X2
     return .simdShuffle (.vbroadcast32x2 .int (← length) (← masking) (← vecReg) (← vecMem)),
   vector .p66 0x0F385A [evex256Up [] .w0 (.bytes 16)] do  -- VBROADCASTI32X4
     return .simdShuffle (.vbroadcastBlock .b32 .v128 (← form masking) (← vecReg) (← mem)),
   vector .p66 0x0F385A  -- VBROADCASTI128 VBROADCASTI64X2
       [vex256 [.avx2] .w0, evex256Up [.avx512dq] .w1 (.bytes 16)] do
     return .simdShuffle (.vbroadcastBlock .b64 .v128 (← form masking) (← vecReg) (← mem)),
   vector .p66 0x0F385B [evex512 [.avx512dq] .w0 (.bytes 32)] do  -- VBROADCASTI32X8
     return .simdShuffle (.vbroadcastBlock .b32 .v256 (← form masking) (← vecReg) (← mem)),
   vector .p66 0x0F385B [evex512 [] .w1 (.bytes 32)] do  -- VBROADCASTI64X4
     return .simdShuffle (.vbroadcastBlock .b64 .v256 (← form masking) (← vecReg) (← mem)),
   given [.only64] <| vector .pF3 0x0F385C [vex128 [.amxTile, .amxBf16] .w0] do  -- TDPBF16PS
     return .amx (.multiplyAdd .tdpbf16ps (← tileReg) (← tileRm) (← vvvvTile)),
   given [.only64] <| vector .pF2 0x0F385C [vex128 [.amxTile, .amxFp16] .w0] do  -- TDPFP16PS
     return .amx (.multiplyAdd .tdpfp16ps (← tileReg) (← tileRm) (← vvvvTile)),
   given [.only64] <| vector .np 0x0F385E [vex128 [.amxTile, .amxInt8] .w0] do  -- TDPBUUD
     return .amx (.multiplyAdd (.int8 .unsigned .unsigned) (← tileReg) (← tileRm) (← vvvvTile)),
   given [.only64] <| vector .p66 0x0F385E [vex128 [.amxTile, .amxInt8] .w0] do  -- TDPBUSD
     return .amx (.multiplyAdd (.int8 .unsigned .signed) (← tileReg) (← tileRm) (← vvvvTile)),
   given [.only64] <| vector .pF3 0x0F385E [vex128 [.amxTile, .amxInt8] .w0] do  -- TDPBSUD
     return .amx (.multiplyAdd (.int8 .signed .unsigned) (← tileReg) (← tileRm) (← vvvvTile)),
   given [.only64] <| vector .pF2 0x0F385E [vex128 [.amxTile, .amxInt8] .w0] do  -- TDPBSSD
     return .amx (.multiplyAdd (.int8 .signed .signed) (← tileReg) (← tileRm) (← vvvvTile))]

def row0F386x : List Line :=
  [vector .p66 0x0F3862 [evex [.avx512vbmi2] .w0 (.bytes 1)] do  -- VPEXPANDB
     return .simdShuffle (.vexpand .b8 (← length) (← masking) (← vecReg) (← vecMem)),
   vector .p66 0x0F3862 [evex [.avx512vbmi2] .w1 (.bytes 2)] do  -- VPEXPANDW
     return .simdShuffle (.vexpand .b16 (← length) (← masking) (← vecReg) (← vecMem)),
   vector .p66 0x0F3863 [evex [.avx512vbmi2] .w0 (.bytes 1)] do  -- VPCOMPRESSB
     return .simdShuffle (.vcompress .b8 (← vecDest)),
   vector .p66 0x0F3863 [evex [.avx512vbmi2] .w1 (.bytes 2)] do  -- VPCOMPRESSW
     return .simdShuffle (.vcompress .b16 (← vecDest)),
   vector .p66 0x0F3864 [evex32] do  -- VPBLENDMD
     return .simdShuffle (.vblendm .b32 (← packed vecSource)),
   vector .p66 0x0F3864 [evex64] do  -- VPBLENDMQ
     return .simdShuffle (.vblendm .b64 (← packed vecSource)),
   vector .p66 0x0F3865 [evex32] do  -- VBLENDMPS
     return .simdShuffle (.vblendm .single (← packed vecSource)),
   vector .p66 0x0F3865 [evex64] do  -- VBLENDMPD
     return .simdShuffle (.vblendm .double (← packed vecSource)),
   vector .p66 0x0F3866 [evex [.avx512bw] .w0 .fullMem] do  -- VPBLENDMB
     return .simdShuffle (.vblendm .b8 (← packed vecSource)),
   vector .p66 0x0F3866 [evex [.avx512bw] .w1 .fullMem] do  -- VPBLENDMW
     return .simdShuffle (.vblendm .b16 (← packed vecSource)),
   vector .p66 0x0F3867 [evexWhen .avx10Aux .w0 (.full 4)] do  -- VCVT2PS2PHX
     return .simdConvert (.vcvt2ps2phx (← packed (floatSource er))),
   vector .pF2 0x0F3868 [evex [.avx512vp2intersect] .w0 (.full 4)] do  -- VP2INTERSECTD
     return .simdCompare (.vp2intersect .b32 (← length) (← maskPair) (← vvvvVec) (← vecSource)),
   vector .pF2 0x0F3868 [evex [.avx512vp2intersect] .w1 (.full 8)] do  -- VP2INTERSECTQ
     return .simdCompare (.vp2intersect .b64 (← length) (← maskPair) (← vvvvVec) (← vecSource)),
   given [.only64] <| vector .np 0x0F386C [vex128 [.amxComplex] .w0] do  -- TCMMRLFP16PS
     return .amx (.multiplyAdd .tcmmrlfp16ps (← tileReg) (← tileRm) (← vvvvTile)),
   given [.only64] <| vector .p66 0x0F386C [vex128 [.amxComplex] .w0] do  -- TCMMIMFP16PS
     return .amx (.multiplyAdd .tcmmimfp16ps (← tileReg) (← tileRm) (← vvvvTile)),
   given [.only64] <| vector .np 0x0F386D [evex512 [.amxAvx512] .w0 .fullMem] do  -- TCVTROWPS2PHH
     let src ← evexTileRm
     return .amx (.rowToVector (.tcvtrowps2 .half .high) (← vecReg) src (← rowInReg)),
   given [.only64] <| vector .p66 0x0F386D [evex512 [.amxAvx512] .w0 .fullMem] do  -- TCVTROWPS2PHL
     let src ← evexTileRm
     return .amx (.rowToVector (.tcvtrowps2 .half .low) (← vecReg) src (← rowInReg)),
   given [.only64] <| vector .pF3 0x0F386D  -- TCVTROWPS2BF16L
       [evex512 [.amxAvx512] .w0 .fullMem] do
     let src ← evexTileRm
     return .amx (.rowToVector (.tcvtrowps2 .bfloat16 .low) (← vecReg) src (← rowInReg)),
