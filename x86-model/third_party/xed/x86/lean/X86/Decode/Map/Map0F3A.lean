
















        evex [.vpclmulqdq] .wig .fullMem] do
       (.blendv .b32 (.vex (← vexLength) (← vecReg) (← vvvvVec) (← vecMem) (← is4))),
       (.blendv .b64 (.vex (← vexLength) (← vecReg) (← vvvvVec) (← vecMem) (← is4))),
       (.blendv .b8 (.vex (← vexLength) (← vecReg) (← vvvvVec) (← vecMem) (← is4)))]
       (.fpclassPacked .bfloat16 (← length) (← mergeMask) (← maskReg) (← vecSource) (← imm8)),
       (.fpclassPacked .double (← length) (← mergeMask) (← maskReg) (← vecSource) (← imm8)),
       (.fpclassPacked .half (← length) (← mergeMask) (← maskReg) (← vecSource) (← imm8)),
       (.fpclassPacked .single (← length) (← mergeMask) (← maskReg) (← vecSource) (← imm8)),
       (.pcmpstr (← encoding) (← vecReg) (← vecMem) (← strControl .implicit .bitMask .charMask)),
       (← strControl (.explicit (← opSize32or64)) .bitMask .charMask)),
       (← strControl (.explicit (← opSize32or64)) .firstIndex .lastIndex)),
       (← strControl .implicit .firstIndex .lastIndex)),
       [evex512 [.amxAvx512] .w0 .fullMem] do
       [evex512 [.amxAvx512] .w0 .fullMem] do
       [sse [.gfni], vex [.gfni, .avx] .w1, evex [.gfni] .w1 (.full 8)] do
       [sse [.gfni], vex [.gfni, .avx] .w1, evex [.gfni] .w1 (.full 8)] do
       [sse [.pclmulqdq], vex128 [.pclmulqdq, .avx] .wig, vex256 [.vpclmulqdq] .wig,
       [sse [.sse41], vexAvx128, evex128 [.avx512dq] .wig (.bytes 4)] do
       [sse [.sse41], vexAvx128, evex128 [.avx512dq] .wig (.bytes 4)] do
       [sse [.sse41], vexAvx128, evex128 [.avx512dq] .wig (.bytes 8)] do
       [sse [.sse41], vexAvx128, evex128 [.avx512dq] .wig (.bytes 8)] do
       [vex128 [.avx] .w1] do
       [vex128 [.avx] .w1] do
       [vex256 [.avx2] .w0, evex256Up [.avx512dq] .w1 (.bytes 16)] do
       [vex256 [.avx2] .w0, evex256Up [.avx512dq] .w1 (.bytes 16)] do
       [vex256 [.avx2] .w0] do
       [vex256 [.avx2] .w0] do
       [vex256 [.avx] .w0, evex256Up [.avx512dq] .w1 (.bytes 16)] do
       [vex256 [.avx] .w0, evex256Up [.avx512dq] .w1 (.bytes 16)] do
     let _ ← imm8
     let control ← imm8
     let control ← imm8
     let control ← imm8
     let control ← imm8
     let src ← evexTileRm
     let src ← evexTileRm
     let src ← evexTileRm
     let src ← evexTileRm
     let src ← evexTileRm
     let src ← evexTileRm
     let src ← vecMem
     let src ← vecMem
     let v ← maskOperands (floatScalar sae)
     let v ← maskOperands (floatSource sae)
     let v ← maskOperands (floatSource sae)
     let v ← maskOperands vecSource
     let v ← maskOperands vecSource
     let v ← maskOperands vecSource
     let v ← maskOperands vecSource
     let v ← maskOperands vecSource
     let v ← maskOperands vecSource
     let v ← maskOperands vecSource
     let v ← maskOperands vecSource
     let v ← mergeInto vecMem
     let v ← packed (floatSource sae)
     let v ← packed (floatSource sae)
     let v ← packed (floatSource sae)
     let v ← packed (floatSource sae)
     let v ← packed (floatSource sae)
     let v ← packed (floatSource sae)
     let v ← packed (floatSource sae)
     let v ← packed (floatSource sae)
     let v ← packed invalid
     let v ← packed invalid
     let v ← scalar (floatScalar sae)
     let v ← scalar (floatScalar sae)
     let v ← scalar (floatScalar sae)
     let v ← scalar (floatScalar sae)
     let v ← scalar (floatScalar sae)
     let v ← scalar (floatScalar sae)
     let v ← scalar (floatScalar sae)
     let v ← scalar (floatScalar sae)
     let v ← scalar (floatScalar sae)
     let v ← scalar (floatScalar sae)
     let v ← scalar (floatScalar sae)
     let v ← scalar (floatScalar sae)
     let v ← scalar (floatScalar sae)
     let v ← scalar (floatScalar sae)
     let v ← scalar (floatScalar sae)
     let v ← scalar (floatScalar sae)
     let v ← unary (floatSource sae)
     let v ← unary (floatSource sae)
     let v ← unary (floatSource sae)
     let v ← unary (floatSource sae)
     let v ← unary (floatSource sae)
     let v ← unary (floatSource sae)
     let v ← unary (floatSource sae)
     let v ← unary (floatSource sae)
     let v ← unary (floatSource sae)
     let v ← unary (floatSource sae)
     let v ← unary (floatSource sae)
     let v ← unary (floatSource sae)
     let v ← unmasked
     mayRejectUnless .hresetOperand ((← modrm) == 0xC0#8)
     return .amx (.rowToVector (.tcvtrowps2 .bfloat16 .high) (← vecReg) src (← rowInImm)),
     return .amx (.rowToVector (.tcvtrowps2 .bfloat16 .low) (← vecReg) src (← rowInImm)),
     return .amx (.rowToVector (.tcvtrowps2 .half .high) (← vecReg) src (← rowInImm)),
     return .amx (.rowToVector (.tcvtrowps2 .half .low) (← vecReg) src (← rowInImm))]
     return .amx (.rowToVector .tcvtrowd2ps (← vecReg) src (← rowInImm)),
     return .amx (.rowToVector .tilemovrow (← vecReg) src (← rowInImm)),
     return .crypto (.aeskeygenassist (← encoding) (← vecReg) (← vecMem) (← imm8))]
     return .crypto (.gf2p8affine .fieldInverse (← packed vecSource) (← imm8))]
     return .crypto (.gf2p8affine .plain (← packed vecSource) (← imm8)),
     return .crypto (.pclmulqdq v (halfAt control 0) (halfAt control 4)),
     return .crypto (.sha (.sha1rnds4 (← sha1Stage)) (← vecReg) src),
     return .crypto (.sm3 (.rnds2 ((← imm8).slice 1 5)) (← vecReg) (← vvvvVec) src),
     return .opmask (.kshift .left .b16 (← maskReg) (← maskRm) (← imm8)),
     return .opmask (.kshift .left .b32 (← maskReg) (← maskRm) (← imm8)),
     return .opmask (.kshift .left .b64 (← maskReg) (← maskRm) (← imm8)),
     return .opmask (.kshift .left .b8 (← maskReg) (← maskRm) (← imm8)),
     return .opmask (.kshift .right .b16 (← maskReg) (← maskRm) (← imm8)),
     return .opmask (.kshift .right .b32 (← maskReg) (← maskRm) (← imm8)),
     return .opmask (.kshift .right .b64 (← maskReg) (← maskRm) (← imm8)),
     return .opmask (.kshift .right .b8 (← maskReg) (← maskRm) (← imm8)),
     return .privileged .hreset,
     return .shift (.rorx (← opSize32or64) (← regGpr) (← rm) (← imm8))]
     return .simdCompare
     return .simdCompare (.pcmpstr (← encoding) (← vecReg) (← vecMem)
     return .simdCompare (.pcmpstr (← encoding) (← vecReg) (← vecMem)
     return .simdCompare (.pcmpstr (← encoding) (← vecReg) (← vecMem)
     return .simdCompare (.vpcmp (← signedPredicate) .b16 v)]
     return .simdCompare (.vpcmp (← signedPredicate) .b32 v),
     return .simdCompare (.vpcmp (← signedPredicate) .b64 v)]
     return .simdCompare (.vpcmp (← signedPredicate) .b8 v),
     return .simdCompare (.vpcmp (← unsignedPredicate) .b16 v),
     return .simdCompare (.vpcmp (← unsignedPredicate) .b32 v),
     return .simdCompare (.vpcmp (← unsignedPredicate) .b64 v),
     return .simdCompare (.vpcmp (← unsignedPredicate) .b8 v),
     return .simdConvert (← convertToHalves),
     return .simdFloat (.cmpPackedToMask (← floatPredicate) .bfloat16 v),
     return .simdFloat (.cmpPackedToMask (← floatPredicate) .half v),
     return .simdFloat (.cmpScalarToMask (← floatPredicate) .half v.mask v.dst v.left v.right),
     return .simdFloat (.dpp .double v (control.slice 4 4) (control.slice 0 4)),
     return .simdFloat (.dpp .single v (control.slice 4 4) (control.slice 0 4)),
     return .simdInt (.doubleShiftImm .left .b16 (← packed vecSource) (← imm8)),
     return .simdInt (.doubleShiftImm .left .b32 (← packed vecSource) (← imm8)),
     return .simdInt (.doubleShiftImm .left .b64 (← packed vecSource) (← imm8)),
     return .simdInt (.doubleShiftImm .right .b16 (← packed vecSource) (← imm8)),
     return .simdInt (.doubleShiftImm .right .b32 (← packed vecSource) (← imm8)),
     return .simdInt (.doubleShiftImm .right .b64 (← packed vecSource) (← imm8)),
     return .simdInt (.slidingSum .mpsadbw (← packed vecMem) (← imm8)),
     return .simdInt (.slidingSum .mpsadbw (← packed vecMem) (← imm8)),
     return .simdInt (.slidingSum .vdbpsadbw (← packed vecMem) (← imm8)),
     return .simdInt (.vpternlog .b32 (← packed vecSource) (← imm8)),
     return .simdInt (.vpternlog .b64 (← packed vecSource) (← imm8)),
     return .simdMath
     return .simdMath
     return .simdMath
     return .simdMath
     return .simdMath (.binaryPacked (.fixupimm (← imm8)) .double v),
     return .simdMath (.binaryPacked (.fixupimm (← imm8)) .single v),
     return .simdMath (.binaryPacked (← minmaxOp) .bfloat16 v),
     return .simdMath (.binaryPacked (← minmaxOp) .double v),
     return .simdMath (.binaryPacked (← minmaxOp) .half v),
     return .simdMath (.binaryPacked (← minmaxOp) .single v),
     return .simdMath (.binaryPacked (← rangeOp) .double v),
     return .simdMath (.binaryPacked (← rangeOp) .single v),
     return .simdMath (.binaryScalar (.fixupimm (← imm8)) .double v),
     return .simdMath (.binaryScalar (.fixupimm (← imm8)) .single v),
     return .simdMath (.binaryScalar (← minmaxOp) .double v),
     return .simdMath (.binaryScalar (← minmaxOp) .half v),
     return .simdMath (.binaryScalar (← minmaxOp) .single v),
     return .simdMath (.binaryScalar (← rangeOp) .double v),
     return .simdMath (.binaryScalar (← rangeOp) .single v),
     return .simdMath (.fpclassScalar .double (← mergeMask) (← maskReg) (← vecMem) (← imm8))]
     return .simdMath (.fpclassScalar .half (← mergeMask) (← maskReg) (← vecMem) (← imm8)),
     return .simdMath (.fpclassScalar .single (← mergeMask) (← maskReg) (← vecMem) (← imm8)),
     return .simdMath (.unaryPacked (.reduce (← grid .bfloat16)) .bfloat16 v),
     return .simdMath (.unaryPacked (.reduce (← grid .double)) .double v),
     return .simdMath (.unaryPacked (.reduce (← grid .half)) .half v),
     return .simdMath (.unaryPacked (.reduce (← grid .single)) .single v),
     return .simdMath (.unaryPacked (.round (← grid .bfloat16)) .bfloat16 v),
     return .simdMath (.unaryPacked (.round (← grid .double)) .double v),
     return .simdMath (.unaryPacked (.round (← grid .half)) .half v),
     return .simdMath (.unaryPacked (.round (← grid .single)) .single v),
     return .simdMath (.unaryPacked (← getmantOp) .bfloat16 v),
     return .simdMath (.unaryPacked (← getmantOp) .double v),
     return .simdMath (.unaryPacked (← getmantOp) .half v),
     return .simdMath (.unaryPacked (← getmantOp) .single v),
     return .simdMath (.unaryScalar (.reduce (← grid .double)) .double v)]
     return .simdMath (.unaryScalar (.reduce (← grid .half)) .half v),
     return .simdMath (.unaryScalar (.reduce (← grid .single)) .single v),
     return .simdMath (.unaryScalar (.round (← grid .double)) .double v),
     return .simdMath (.unaryScalar (.round (← grid .half)) .half v),
     return .simdMath (.unaryScalar (.round (← grid .single)) .single v),
     return .simdMath (.unaryScalar (← getmantOp) .double v)]
     return .simdMath (.unaryScalar (← getmantOp) .half v),
     return .simdMath (.unaryScalar (← getmantOp) .single v),
     return .simdMove (.extractps (← encoding) (← gprMem) (← vecReg) (← imm8)),
     return .simdMove (.insertps v (control.slice 6 2) (control.slice 4 2) (control.slice 0 4)),
     return .simdMove (.pextr (← encoding) .b16 (← gprMem) (← vecReg) (← imm8)),
     return .simdMove (.pextr (← encoding) .b32 (← gprMem) (← vecReg) (← imm8)),
     return .simdMove (.pextr (← encoding) .b32 (← gprMem) (← vecReg) (← imm8)),
     return .simdMove (.pextr (← encoding) .b64 (← gprMem) (← vecReg) (← imm8)),
     return .simdMove (.pextr (← encoding) .b8 (← gprMem) (← vecReg) (← imm8)),
     return .simdMove (.pinsr .b32 (← mergeInto gprMem) (← imm8)),
     return .simdMove (.pinsr .b32 (← mergeInto gprMem) (← imm8)),
     return .simdMove (.pinsr .b64 (← mergeInto gprMem) (← imm8)),
     return .simdMove (.pinsr .b8 (← mergeInto gprMem) (← imm8)),
     return .simdMove (.vextract .b32 .v128 (← vecDest) (← imm8)),
     return .simdMove (.vextract .b32 .v256 (← vecDest) (← imm8)),
     return .simdMove (.vextract .b64 .v128 (← vecDest) (← imm8)),
     return .simdMove (.vextract .b64 .v256 (← vecDest) (← imm8)),
     return .simdMove (.vextract .double .v128 (← vecDest) (← imm8)),
     return .simdMove (.vextract .double .v256 (← vecDest) (← imm8)),
     return .simdMove (.vextract .single .v128 (← vecDest) (← imm8)),
     return .simdMove (.vextract .single .v256 (← vecDest) (← imm8)),
     return .simdMove (.vinsert .b32 .v128 (← packed vecMem) (← imm8)),
     return .simdMove (.vinsert .b32 .v256 (← packed vecMem) (← imm8)),
     return .simdMove (.vinsert .b64 .v128 (← packed vecMem) (← imm8)),
     return .simdMove (.vinsert .b64 .v256 (← packed vecMem) (← imm8)),
     return .simdMove (.vinsert .double .v128 (← packed vecMem) (← imm8)),
     return .simdMove (.vinsert .double .v256 (← packed vecMem) (← imm8)),
     return .simdMove (.vinsert .single .v128 (← packed vecMem) (← imm8)),
     return .simdMove (.vinsert .single .v256 (← packed vecMem) (← imm8)),
     return .simdShuffle
     return .simdShuffle
     return .simdShuffle
     return .simdShuffle (.blend .b16 (← packed invalid) (← imm8)),
     return .simdShuffle (.blend .b32 (← packed invalid) (← imm8)),
     return .simdShuffle (.blend .double (← packed invalid) (← imm8)),
     return .simdShuffle (.blend .single (← packed invalid) (← imm8)),
     return .simdShuffle (.palignr (← orMmx (packed vecMem)) (← imm8))]
     return .simdShuffle (.shuffle .vpermilpd (← orMmx (unary vecSource)) (← imm8)),
     return .simdShuffle (.shuffle .vpermilps (← orMmx (unary vecSource)) (← imm8)),
     return .simdShuffle (.shuffle .vpermpd (← orMmx (unary vecSource)) (← imm8)),
     return .simdShuffle (.shuffle .vpermpd (← orMmx (unary vecSource)) (← imm8)),
     return .simdShuffle (.shuffle .vpermq (← orMmx (unary vecSource)) (← imm8)),
     return .simdShuffle (.shuffle .vpermq (← orMmx (unary vecSource)) (← imm8)),
     return .simdShuffle (.valign .b32 (← packed vecSource) (← imm8)),
     return .simdShuffle (.valign .b64 (← packed vecSource) (← imm8)),
     return .simdShuffle (.vperm2 .float (← vecReg) (← vvvvVec) (← vecMem) (← imm8)),
     return .simdShuffle (.vperm2 .int (← vecReg) (← vvvvVec) (← vecMem) (← imm8)),
     return .simdShuffle (.vshuf .b32 (← packed vecSource) (← imm8)),
     return .simdShuffle (.vshuf .b64 (← packed vecSource) (← imm8)),
     return .simdShuffle (.vshuf .double (← packed vecSource) (← imm8)),
     return .simdShuffle (.vshuf .single (← packed vecSource) (← imm8)),
     skipOperand
   -- AMD may also reject VEX.W here, as for VPEXTRD.
   -- AMD may reject VEX.W outside 64-bit mode. APM 4 VPEXTRD and VPEXTRQ differ on this.
   -- APM 4 lists only the forms of VPERMQ and VPERMPD with W set.
   bfloat16Op .pF2 0x0F3A08 do  -- VRNDSCALEBF16
   bfloat16Op .pF2 0x0F3A26 do  -- VGETMANTBF16
   bfloat16Op .pF2 0x0F3A56 do  -- VREDUCEBF16
   bfloat16Op .pF2 0x0F3A66 do  -- VFPCLASSBF16
   bfloat16Op .pF2 0x0F3AC2 do  -- VCMPBF16
   given [.avx10v2] <| bfloat16Op .pF2 0x0F3A52 do  -- VMINMAXBF16
   given [.avx10v2] <| vector .np 0x0F3A52 [evex16] do  -- VMINMAXPH
   given [.avx10v2] <| vector .np 0x0F3A53 [evexScalar16] do  -- VMINMAXSH
   given [.avx10v2] <| vector .p66 0x0F3A52 [evex [.avx10] .w0 (.full 4)] do  -- VMINMAXPS
   given [.avx10v2] <| vector .p66 0x0F3A52 [evex [.avx10] .w1 (.full 8)] do  -- VMINMAXPD
   given [.avx10v2] <| vector .p66 0x0F3A53 [evexScalar [.avx10] .w0 (.bytes 4)] do  -- VMINMAXSS
   given [.avx10v2] <| vector .p66 0x0F3A53 [evexScalar [.avx10] .w1 (.bytes 8)] do  -- VMINMAXSD
   given [.only64] <| vector .np 0x0F3A07 [evex512 [.amxAvx512] .w0 .fullMem] do  -- TCVTROWPS2PHH
   given [.only64] <| vector .p66 0x0F3A07 [evex512 [.amxAvx512] .w0 .fullMem] do  -- TILEMOVROW
   given [.only64] <| vector .pF2 0x0F3A07  -- TCVTROWPS2BF16H
   given [.only64] <| vector .pF2 0x0F3A77 [evex512 [.amxAvx512] .w0 .fullMem] do  -- TCVTROWPS2PHL
   given [.only64] <| vector .pF3 0x0F3A07 [evex512 [.amxAvx512] .w0 .fullMem] do  -- TCVTROWD2PS
   given [.only64] <| vector .pF3 0x0F3A77  -- TCVTROWPS2BF16L
   given [.w .size32] <| vector .p66 0x0F3A16  -- PEXTRD
   given [.w .size32] <| vector .p66 0x0F3A22  -- PINSRD
   given [.w .size64] <| vector .p66 0x0F3A16  -- PEXTRQ
   given [.w .size64] <| vector .p66 0x0F3A22  -- PINSRQ
   lenient .laneMoveWithW <| given [.amd, .not64] <| vector .p66 0x0F3A16  -- VPEXTRD
   lenient .laneMoveWithW <| given [.amd, .not64] <| vector .p66 0x0F3A22  -- VPINSRD
   lenient .vpermqWithoutW <| given [.amd] <| vector .p66 0x0F3A00  -- VPERMQ
   lenient .vpermqWithoutW <| given [.amd] <| vector .p66 0x0F3A01  -- VPERMPD
   vector .np 0x0F3A08 [evex16] do  -- VRNDSCALEPH
   vector .np 0x0F3A0A [evexScalar16] do  -- VRNDSCALESH
   vector .np 0x0F3A26 [evex16] do  -- VGETMANTPH
   vector .np 0x0F3A27 [evexScalar16] do  -- VGETMANTSH
   vector .np 0x0F3A56 [evex16] do  -- VREDUCEPH
   vector .np 0x0F3A57 [evexScalar16] do  -- VREDUCESH
   vector .np 0x0F3A66 [evex16] do  -- VFPCLASSPH
   vector .np 0x0F3A67 [evexScalar16] do  -- VFPCLASSSH
   vector .np 0x0F3ACC [sse [.sha]] do  -- SHA1RNDS4
   vector .p66 0x0F3A01 [vex256 [.avx2] .w1, evex256Up [] .w1 (.full 8)] do  -- VPERMPD
   vector .p66 0x0F3A02 [vex [.avx2] .w0] do  -- VPBLENDD
   vector .p66 0x0F3A03 [evex32] do  -- VALIGND
   vector .p66 0x0F3A03 [evex64] do  -- VALIGNQ
   vector .p66 0x0F3A04 [vex [.avx] .w0, evex32] do  -- VPERMILPS
   vector .p66 0x0F3A05 [vex [.avx] .w0, evex64] do  -- VPERMILPD
   vector .p66 0x0F3A06 [vex256 [.avx] .w0] do  -- VPERM2F128
   vector .p66 0x0F3A08 [sse [.sse41], vexAvx, evex32] do  -- ROUNDPS VRNDSCALEPS
   vector .p66 0x0F3A09 [sse [.sse41], vexAvx, evex64] do  -- ROUNDPD VRNDSCALEPD
   vector .p66 0x0F3A0A [sse [.sse41], vexAvx, evexScalar32] do  -- ROUNDSS VRNDSCALESS
   vector .p66 0x0F3A0B [sse [.sse41], vexAvx, evexScalar64] do  -- ROUNDSD VRNDSCALESD
   vector .p66 0x0F3A0C [sse [.sse41], vexAvx] do  -- BLENDPS
   vector .p66 0x0F3A0D [sse [.sse41], vexAvx] do  -- BLENDPD
   vector .p66 0x0F3A0E [sinceSse41] do  -- PBLENDW
   vector .p66 0x0F3A0F [sinceSsse3, evexBw] do  -- PALIGNR
   vector .p66 0x0F3A15 [sse [.sse41], vexAvx128, evex128 [.avx512bw] .wig (.bytes 2)] do  -- PEXTRW
   vector .p66 0x0F3A17 [sse [.sse41], vexAvx128, evex128 [] .wig (.bytes 4)] do  -- EXTRACTPS
   vector .p66 0x0F3A18  -- VINSERTF128 VINSERTF64X2
   vector .p66 0x0F3A18 [evex256Up [] .w0 (.bytes 16)] do  -- VINSERTF32X4
   vector .p66 0x0F3A19  -- VEXTRACTF128 VEXTRACTF64X2
   vector .p66 0x0F3A19 [evex256Up [] .w0 (.bytes 16)] do  -- VEXTRACTF32X4
   vector .p66 0x0F3A1A [evex512 [.avx512dq] .w0 (.bytes 32)] do  -- VINSERTF32X8
   vector .p66 0x0F3A1A [evex512 [] .w1 (.bytes 32)] do  -- VINSERTF64X4
   vector .p66 0x0F3A1B [evex512 [.avx512dq] .w0 (.bytes 32)] do  -- VEXTRACTF32X8
   vector .p66 0x0F3A1B [evex512 [] .w1 (.bytes 32)] do  -- VEXTRACTF64X4
   vector .p66 0x0F3A1D [vex [.f16c] .w0, evex [] .w0 .halfMem] do  -- VCVTPS2PH
   vector .p66 0x0F3A1E [evex32] do  -- VPCMPUD
   vector .p66 0x0F3A1E [evex64] do  -- VPCMPUQ
   vector .p66 0x0F3A1F [evex32] do  -- VPCMPD
   vector .p66 0x0F3A1F [evex64] do  -- VPCMPQ
   vector .p66 0x0F3A21 [sse [.sse41], vexAvx128, evex128 [] .w0 (.bytes 4)] do  -- INSERTPS
   vector .p66 0x0F3A23 [evex256Up [] .w0 (.full 4)] do  -- VSHUFF32X4
   vector .p66 0x0F3A23 [evex256Up [] .w1 (.full 8)] do  -- VSHUFF64X2
   vector .p66 0x0F3A25 [evex32] do  -- VPTERNLOGD
   vector .p66 0x0F3A25 [evex64] do  -- VPTERNLOGQ
   vector .p66 0x0F3A26 [evex32] do  -- VGETMANTPS
   vector .p66 0x0F3A26 [evex64] do  -- VGETMANTPD
   vector .p66 0x0F3A27 [evexScalar32] do  -- VGETMANTSS
   vector .p66 0x0F3A27 [evexScalar64] do  -- VGETMANTSD
   vector .p66 0x0F3A30 [vex128 [.avx512f] .w1] do  -- KSHIFTRW
   vector .p66 0x0F3A31 [vex128 [.avx512bw] .w0] do  -- KSHIFTRD
   vector .p66 0x0F3A31 [vex128 [.avx512bw] .w1] do  -- KSHIFTRQ
   vector .p66 0x0F3A32 [vex128 [.avx512dq] .w0] do  -- KSHIFTLB
   vector .p66 0x0F3A32 [vex128 [.avx512f] .w1] do  -- KSHIFTLW
   vector .p66 0x0F3A33 [vex128 [.avx512bw] .w0] do  -- KSHIFTLD
   vector .p66 0x0F3A33 [vex128 [.avx512bw] .w1] do  -- KSHIFTLQ
   vector .p66 0x0F3A38  -- VINSERTI128 VINSERTI64X2
   vector .p66 0x0F3A38 [evex256Up [] .w0 (.bytes 16)] do  -- VINSERTI32X4
   vector .p66 0x0F3A39  -- VEXTRACTI128 VEXTRACTI64X2
   vector .p66 0x0F3A39 [evex256Up [] .w0 (.bytes 16)] do  -- VEXTRACTI32X4
   vector .p66 0x0F3A3A [evex512 [.avx512dq] .w0 (.bytes 32)] do  -- VINSERTI32X8
   vector .p66 0x0F3A3A [evex512 [] .w1 (.bytes 32)] do  -- VINSERTI64X4
   vector .p66 0x0F3A3B [evex512 [.avx512dq] .w0 (.bytes 32)] do  -- VEXTRACTI32X8
   vector .p66 0x0F3A3B [evex512 [] .w1 (.bytes 32)] do  -- VEXTRACTI64X4
   vector .p66 0x0F3A3E [evex [.avx512bw] .w0 .fullMem] do  -- VPCMPUB
   vector .p66 0x0F3A3E [evex [.avx512bw] .w1 .fullMem] do  -- VPCMPUW
   vector .p66 0x0F3A3F [evex [.avx512bw] .w0 .fullMem] do  -- VPCMPB
   vector .p66 0x0F3A3F [evex [.avx512bw] .w1 .fullMem] do  -- VPCMPW
   vector .p66 0x0F3A41 [sse [.sse41], vexAvx128] do  -- DPPD
   vector .p66 0x0F3A42 [evex [.avx512bw] .w0 .fullMem] do  -- VDBPSADBW
   vector .p66 0x0F3A42 [sinceSse41] do  -- MPSADBW
   vector .p66 0x0F3A43 [evex256Up [] .w0 (.full 4)] do  -- VSHUFI32X4
   vector .p66 0x0F3A43 [evex256Up [] .w1 (.full 8)] do  -- VSHUFI64X2
   vector .p66 0x0F3A44  -- PCLMULQDQ
   vector .p66 0x0F3A46 [vex256 [.avx2] .w0] do  -- VPERM2I128
   vector .p66 0x0F3A4A [vex [.avx] .w0] do  -- VBLENDVPS
   vector .p66 0x0F3A4B [vex [.avx] .w0] do  -- VBLENDVPD
   vector .p66 0x0F3A4C [vexInt .w0] do  -- VPBLENDVB
   vector .p66 0x0F3A50 [evex [.avx512dq] .w1 (.full 8)] do  -- VRANGEPD
   vector .p66 0x0F3A51 [evexScalar [.avx512dq] .w0 (.bytes 4)] do  -- VRANGESS
   vector .p66 0x0F3A51 [evexScalar [.avx512dq] .w1 (.bytes 8)] do  -- VRANGESD
   vector .p66 0x0F3A54 [evex32] do  -- VFIXUPIMMPS
   vector .p66 0x0F3A54 [evex64] do  -- VFIXUPIMMPD
   vector .p66 0x0F3A55 [evexScalar32] do  -- VFIXUPIMMSS
   vector .p66 0x0F3A55 [evexScalar64] do  -- VFIXUPIMMSD
   vector .p66 0x0F3A56 [evex [.avx512dq] .w0 (.full 4)] do  -- VREDUCEPS
   vector .p66 0x0F3A56 [evex [.avx512dq] .w1 (.full 8)] do  -- VREDUCEPD
   vector .p66 0x0F3A57 [evexScalar [.avx512dq] .w0 (.bytes 4)] do  -- VREDUCESS
   vector .p66 0x0F3A57 [evexScalar [.avx512dq] .w1 (.bytes 8)] do  -- VREDUCESD
   vector .p66 0x0F3A61 [sse [.sse42], vexAvx128] do  -- PCMPESTRI
   vector .p66 0x0F3A62 [sse [.sse42], vexAvx128] do  -- PCMPISTRM
   vector .p66 0x0F3A63 [sse [.sse42], vexAvx128] do  -- PCMPISTRI
   vector .p66 0x0F3A66 [evex [.avx512dq] .w0 (.full 4)] do  -- VFPCLASSPS
   vector .p66 0x0F3A66 [evex [.avx512dq] .w1 (.full 8)] do  -- VFPCLASSPD
   vector .p66 0x0F3A67 [evexScalar [.avx512dq] .w0 (.bytes 4)] do  -- VFPCLASSSS
   vector .p66 0x0F3A67 [evexScalar [.avx512dq] .w1 (.bytes 8)] do  -- VFPCLASSSD
   vector .p66 0x0F3A71 [evex [.avx512vbmi2] .w0 (.full 4)] do  -- VPSHLDD
   vector .p66 0x0F3A71 [evex [.avx512vbmi2] .w1 (.full 8)] do  -- VPSHLDQ
   vector .p66 0x0F3A72 [evex [.avx512vbmi2] .w1 .fullMem] do  -- VPSHRDW
   vector .p66 0x0F3A73 [evex [.avx512vbmi2] .w0 (.full 4)] do  -- VPSHRDD
   vector .p66 0x0F3A73 [evex [.avx512vbmi2] .w1 (.full 8)] do  -- VPSHRDQ
   vector .p66 0x0F3ACE  -- GF2P8AFFINEQB
   vector .p66 0x0F3ACF  -- GF2P8AFFINEINVQB
   vector .p66 0x0F3ADF [sse [.aes], vex128 [.aes, .avx] .wig] do  -- AESKEYGENASSIST
   vector .pF2 0x0F3AF0 [vexOrApx [.bmi2] .wig] do  -- RORX
   vector .pF3 0x0F3A42 [evexWhen .avx10v2 .w0 .fullMem] do  -- VMPSADBW
   vector .pF3 0x0F3AC2 [evexScalar16] do  -- VCMPSH
  [op 0x0F3AF0 [.mandatory .pF3, .has .hreset] do  -- HRESET
  [vector .np 0x0F3AC2 [evex16] do  -- VCMPPH
  [vector .p66 0x0F3A00 [vex256 [.avx2] .w1, evex256Up [] .w1 (.full 8)] do  -- VPERMQ
  [vector .p66 0x0F3A14 [sse [.sse41], vexAvx128, evex128 [.avx512bw] .wig (.bytes 1)] do  -- PEXTRB
  [vector .p66 0x0F3A20 [sse [.sse41], vexAvx128, evex128 [.avx512bw] .wig (.bytes 1)] do  -- PINSRB
  [vector .p66 0x0F3A30 [vex128 [.avx512dq] .w0] do  -- KSHIFTRB
  [vector .p66 0x0F3A40 [sse [.sse41], vexAvx] do  -- DPPS
  [vector .p66 0x0F3A50 [evex [.avx512dq] .w0 (.full 4)] do  -- VRANGEPS
  [vector .p66 0x0F3A60 [sse [.sse42], vexAvx128] do  -- PCMPESTRM
  [vector .p66 0x0F3A70 [evex [.avx512vbmi2] .w1 .fullMem] do  -- VPSHLDW
  [vector .p66 0x0F3ADE [vex128 [.sm3, .avx] .w0] do  -- VSM3RNDS2
  row0F3A0x ++ row0F3A1x ++ row0F3A2x ++ row0F3A3x ++ row0F3A4x ++ row0F3A5x ++ row0F3A6x ++
  row0F3A7x ++ row0F3ACx ++ row0F3ADx ++ row0F3AFx
--
--
--
--       http://www.apache.org/licenses/LICENSE-2.0
--   distributed under the License is distributed on an "AS IS" BASIS,
--   Licensed under the Apache License, Version 2.0 (the "License");
--   limitations under the License.
--   See the License for the specific language governing permissions and
--   Unless required by applicable law or agreed to in writing, software
--   WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
--   you may not use this file except in compliance with the License.
--   You may obtain a copy of the License at
-- Copyright (c) 2016 Intel Corporation
-- Copyright (c) 2019 Intel Corporation
-- Copyright (c) 2020 Intel Corporation
-- Copyright (c) 2021 Intel Corporation
-- Copyright (c) 2022 Intel Corporation
-- Copyright (c) 2023 Intel Corporation
-- Copyright (c) 2024 Intel Corporation
-- Modified by Anthropic, 2026-12-13
/-! Opcodes after 0F 3A. SDM 2D Table A-5.
/-- SDM 2A HRESET shows one ModRM byte and does not refuse the others. -/
@[expose] public section
def map0F3ALines : List Line :=
def row0F3A0x : List Line :=
def row0F3A1x : List Line :=
def row0F3A2x : List Line :=
def row0F3A3x : List Line :=
def row0F3A4x : List Line :=
def row0F3A5x : List Line :=
def row0F3A6x : List Line :=
def row0F3A7x : List Line :=
def row0F3ACx : List Line :=
def row0F3ADx : List Line :=
def row0F3AFx : List Line :=
end X86.Decode
Modified from the data files of Intel XED, Copyright (c) 2016-2024 Intel Corporation (NOTICE). -/
module
namespace X86.Decode
open Insn DecodeM Field
public import X86.Decode.Line
public import X86.Decode.SimdField
