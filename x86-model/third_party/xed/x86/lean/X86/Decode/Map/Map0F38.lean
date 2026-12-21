





















       [evex512 [.amxAvx512] .w0 .fullMem] do
       [evex512 [.amxAvx512] .w0 .fullMem] do
       [sse [.aes], vex128 [.aes, .avx] .wig, vex256 [.vaes] .wig, evex [.vaes] .wig .fullMem] do
       [sse [.aes], vex128 [.aes, .avx] .wig, vex256 [.vaes] .wig, evex [.vaes] .wig .fullMem] do
       [sse [.aes], vex128 [.aes, .avx] .wig, vex256 [.vaes] .wig, evex [.vaes] .wig .fullMem] do
       [sse [.aes], vex128 [.aes, .avx] .wig, vex256 [.vaes] .wig, evex [.vaes] .wig .fullMem] do
       [sse [.gfni], vex [.gfni, .avx] .w0, evex [.gfni] .w0 .fullMem] do
       [vex [.avxNeConvert] .w0, evex [.avx512bf16] .w0 (.full 4)] do
       [vex256 [.avx2] .w0, evex256Up [.avx512dq] .w1 (.bytes 16)] do
       [vex256 [.avx] .w0, evex256Up [.avx512dq] .w1 (.bytes 16)] do
       [vexOrApx [.amxTile] .w0] do
       [vexOrApx [.amxTile] .w0] do
       op 0x0F38F0 [.intel, .mandatory .p66, .noRep, .w .size64, .has .movbe, .memory] do
       op 0x0F38F1 [.intel, .mandatory .p66, .noRep, .w .size64, .has .movbe, .memory] do
     (ignoringOperand (.confidential (.keyLocker .aesdec128kl))),
     (ignoringOperand (.confidential (.keyLocker .aesdec256kl))),
     (ignoringOperand (.confidential (.keyLocker .aesdecwide128kl))),
     (ignoringOperand (.confidential (.keyLocker .aesdecwide256kl))),
     (ignoringOperand (.confidential (.keyLocker .aesenc128kl))),
     (ignoringOperand (.confidential (.keyLocker .aesenc256kl))),
     (ignoringOperand (.confidential (.keyLocker .aesencwide128kl))),
     (ignoringOperand (.confidential (.keyLocker .aesencwide256kl))),
     (ignoringOperand (.confidential (.keyLocker .encodekey128))),
     (ignoringOperand (.confidential (.keyLocker .encodekey256))),
     (pure (.amx .tilerelease)),
     let src ← evexTileRm
     let src ← evexTileRm
     let src ← evexTileRm
     let src ← evexTileRm
     let src ← evexTileRm
     let src ← evexTileRm
     let src ← rmGpr
     let src ← vecMem
     let src ← vecMem
     let src ← vecMem
     let src ← vecMem
     let src ← vecMem
     let src ← vecMem
     let src ← vecMem
     let src ← vecMem
     require (rmOf (← modrm) == 0)
     return .amx (.ldtilecfg (← mem)),
     return .amx (.multiplyAdd (.int8 .signed .signed) (← tileReg) (← tileRm) (← vvvvTile))]
     return .amx (.multiplyAdd (.int8 .signed .unsigned) (← tileReg) (← tileRm) (← vvvvTile)),
     return .amx (.multiplyAdd (.int8 .unsigned .signed) (← tileReg) (← tileRm) (← vvvvTile)),
     return .amx (.multiplyAdd (.int8 .unsigned .unsigned) (← tileReg) (← tileRm) (← vvvvTile)),
     return .amx (.multiplyAdd .tcmmimfp16ps (← tileReg) (← tileRm) (← vvvvTile)),
     return .amx (.multiplyAdd .tcmmrlfp16ps (← tileReg) (← tileRm) (← vvvvTile)),
     return .amx (.multiplyAdd .tdpbf16ps (← tileReg) (← tileRm) (← vvvvTile)),
     return .amx (.multiplyAdd .tdpfp16ps (← tileReg) (← tileRm) (← vvvvTile)),
     return .amx (.rowToVector (.tcvtrowps2 .bfloat16 .high) (← vecReg) src (← rowInReg))]
     return .amx (.rowToVector (.tcvtrowps2 .bfloat16 .low) (← vecReg) src (← rowInReg)),
     return .amx (.rowToVector (.tcvtrowps2 .half .high) (← vecReg) src (← rowInReg)),
     return .amx (.rowToVector (.tcvtrowps2 .half .low) (← vecReg) src (← rowInReg)),
     return .amx (.rowToVector .tcvtrowd2ps (← vecReg) src (← rowInReg)),
     return .amx (.rowToVector .tilemovrow (← vecReg) src (← rowInReg)),
     return .amx (.sttilecfg (← mem)),
     return .amx (.tileloadd .none (← tileReg) (← tileAddress)),
     return .amx (.tileloadd .rs (← tileReg) (← tileAddress)),
     return .amx (.tileloadd .rst1 (← tileReg) (← tileAddress)),
     return .amx (.tileloadd .t1 (← tileReg) (← tileAddress)),
     return .amx (.tilestored (← tileAddress) (← tileReg)),
     return .amx (.tilezero (← tileReg)),
     return .arithmetic (.adx .adcx (← opSize32or64) (.inPlace (← regGpr)) (← rm)),
     return .arithmetic (.adx .adox (← opSize32or64) (.inPlace (← regGpr)) (← rm)),
     return .arithmetic (.mulx (← opSize32or64) (← regGpr) (← vvvvGpr) (← rm)),
     return .bitOps (.andn (← opSize32or64) (← regGpr) (← vvvvGpr) (← rm) (← flagEffect)),
     return .bitOps (.bextr (← opSize32or64) (← regGpr) (← rm) (← vvvvGpr) (← flagEffect)),
     return .bitOps (.bls .blsi (← opSize32or64) (← vvvvGpr) (← rm) (← flagEffect)),
     return .bitOps (.bls .blsmsk (← opSize32or64) (← vvvvGpr) (← rm) (← flagEffect)),
     return .bitOps (.bls .blsr (← opSize32or64) (← vvvvGpr) (← rm) (← flagEffect)),
     return .bitOps (.bzhi (← opSize32or64) (← regGpr) (← rm) (← vvvvGpr) (← flagEffect)),
     return .bitOps (.crc32 (← opSizeOrByte) (← regGpr) (← rm)),
     return .bitOps (.pdep (← opSize32or64) (← regGpr) (← vvvvGpr) (← rm)),
     return .bitOps (.pext (← opSize32or64) (← regGpr) (← vvvvGpr) (← rm)),
     return .cet (.wrss (← opSize32or64) (← mem) (← regGpr)),
     return .cet (.wruss (← opSize32or64) (← mem) (← regGpr)),
     return .confidential (.keyLocker (.loadiwkey (← vecReg) (← vecRm))),
     return .crypto (.aes .aesdec (← unmasked)),
     return .crypto (.aes .aesdeclast (← unmasked))]
     return .crypto (.aes .aesenc (← unmasked)),
     return .crypto (.aes .aesenclast (← unmasked)),
     return .crypto (.aesimc (← encoding) (← vecReg) (← vecMem)),
     return .crypto (.gf2p8mulb (← packed vecMem))]
     return .crypto (.sha (.sha1msg .msg1) (← vecReg) src),
     return .crypto (.sha (.sha1msg .msg2) (← vecReg) src),
     return .crypto (.sha (.sha256msg .msg1) (← vecReg) src),
     return .crypto (.sha (.sha256msg .msg2) (← vecReg) src),
     return .crypto (.sha .sha1nexte (← vecReg) src),
     return .crypto (.sha .sha256rnds2 (← vecReg) src),
     return .crypto (.sha512msg .msg1 (← vecReg) (← vecRm)),
     return .crypto (.sha512msg .msg2 (← vecReg) (← vecRm)),
     return .crypto (.sha512rnds2 (← vecReg) (← vvvvVec) (← vecRm)),
     return .crypto (.sm3 (.msg .msg1) (← vecReg) (← vvvvVec) src),
     return .crypto (.sm3 (.msg .msg2) (← vecReg) (← vvvvVec) src),
     return .crypto (.sm4 .key4 (← unmasked)),
     return .crypto (.sm4 .rnds4 (← unmasked)),
     return .exchange (.cmpccxadd (← cond) (← opSize32or64) (← mem) (← regGpr) (← vvvvGpr))]
     return .exchange (.rao .aadd (← opSize32or64) (← mem) (← regGpr)),
     return .exchange (.rao .aand (← opSize32or64) (← mem) (← regGpr)),
     return .exchange (.rao .aor (← opSize32or64) (← mem) (← regGpr)),
     return .exchange (.rao .axor (← opSize32or64) (← mem) (← regGpr))]
     return .move (.enqcmd .enqcmd (← regGpr) (← mem)),
     return .move (.enqcmd .enqcmds (← regGpr) (← mem)),
     return .move (.movbeLoad (← opSize) (← regGpr) (← rm)),
     return .move (.movbeLoad (← opSize) (← regGpr) (← rm)),
     return .move (.movdir64b (← regGpr) (← mem)),
     return .move (.movdiri (← opSize32or64) (← mem) (← regGpr)),
     return .move (.movrs (← opSizeOrByte) (← reg) (← mem)),
     return .move (← movbeStore (← opSize)),
     return .opmask (.maskToLanes .b16 (← length) (← vecReg) (← maskRm)),
     return .opmask (.maskToLanes .b32 (← length) (← vecReg) (← maskRm)),
     return .opmask (.maskToLanes .b64 (← length) (← vecReg) (← maskRm)),
     return .opmask (.maskToLanes .b8 (← length) (← vecReg) (← maskRm)),
     return .opmask (.signsToMask .b16 (← length) (← maskReg) (← vecRm)),
     return .opmask (.signsToMask .b32 (← length) (← maskReg) (← vecRm)),
     return .opmask (.signsToMask .b64 (← length) (← maskReg) (← vecRm)),
     return .opmask (.signsToMask .b8 (← length) (← maskReg) (← vecRm)),
     return .opmask (.vpbroadcastmb2q (← length) (← vecReg) (← maskRm)),
     return .opmask (.vpbroadcastmw2d (← length) (← vecReg) (← maskRm)),
     return .privileged (.invpcid (← regGpr) (← mem)),
     return .shift (.shiftx .sar (← opSize32or64) (← regGpr) (← rm) (← vvvvGpr)),
     return .shift (.shiftx .shl (← opSize32or64) (← regGpr) (← rm) (← vvvvGpr)),
     return .shift (.shiftx .shr (← opSize32or64) (← regGpr) (← rm) (← vvvvGpr)),
     return .simdCompare (.pcmpeq .b64 (← orMmx (packed invalid))),
     return .simdCompare (.pcmpgt .b64 (← orMmx (packed invalid))),
     return .simdCompare (.ptest (← form invalid) (← vecReg) (← vecMem)),
     return .simdCompare (.vp2intersect .b32 (← length) (← maskPair) (← vvvvVec) (← vecSource)),
     return .simdCompare (.vp2intersect .b64 (← length) (← maskPair) (← vvvvVec) (← vecSource)),
     return .simdCompare (.vpcmp .disjoint .b16 (← maskOperands vecSource)),
     return .simdCompare (.vpcmp .disjoint .b32 (← maskOperands vecSource)),
     return .simdCompare (.vpcmp .disjoint .b64 (← maskOperands vecSource)),
     return .simdCompare (.vpcmp .disjoint .b8 (← maskOperands vecSource)),
     return .simdCompare (.vpcmp .equal .b64 (← maskOperands vecSource)),
     return .simdCompare (.vpcmp .greater .b64 (← maskOperands vecSource)),
     return .simdCompare (.vpcmp .overlap .b16 (← maskOperands vecSource)),
     return .simdCompare (.vpcmp .overlap .b32 (← maskOperands vecSource)),
     return .simdCompare (.vpcmp .overlap .b64 (← maskOperands vecSource)),
     return .simdCompare (.vpcmp .overlap .b8 (← maskOperands vecSource)),
     return .simdCompare (.vpconflict .b32 (← unary vecSource)),
     return .simdCompare (.vpconflict .b64 (← unary vecSource)),
     return .simdCompare (.vtest .b32 (← vexLength) (← vecReg) (← vecMem)),
     return .simdCompare (.vtest .b64 (← vexLength) (← vecReg) (← vecMem))]
     return .simdConvert (.biasedToFp8 .bf8 .notFinite (← packed vecSource)),
     return .simdConvert (.halfPairToFp8 .bf8 .notFinite (← packed vecSource)),
     return .simdConvert (.halfToFp8 .bf8 .notFinite (← unary vecSource)),
     return .simdConvert (.loadSingles .bfloat16 .broadcast (← vexLength) (← vecReg) (← mem)),
     return .simdConvert (.loadSingles .bfloat16 .even (← vexLength) (← vecReg) (← mem)),
     return .simdConvert (.loadSingles .bfloat16 .odd (← vexLength) (← vecReg) (← mem)),
     return .simdConvert (.loadSingles .half .broadcast (← vexLength) (← vecReg) (← mem)),
     return .simdConvert (.loadSingles .half .even (← vexLength) (← vecReg) (← mem)),
     return .simdConvert (.loadSingles .half .odd (← vexLength) (← vecReg) (← mem)),
     return .simdConvert (.vcvt2ps2phx (← packed (floatSource er))),
     return .simdConvert (.vcvtne2ps2bf16 (← packed vecSource)),
     return .simdConvert (.vcvtneps2bf16 (← unary vecSource)),
     return .simdConvert (.vcvtph2ps (← unary (floatScalar sae))),
     return .simdFloat (.dotPairs .bfloat16 (← packed vecSource)),
     return .simdFloat (.dotPairs .half (← packed vecSource)),
     return .simdFloat (.fmaAlternating .fmaddsub .o132 .double (← packed (floatSource er))),
     return .simdFloat (.fmaAlternating .fmaddsub .o132 .single (← packed (floatSource er))),
     return .simdFloat (.fmaAlternating .fmaddsub .o213 .double (← packed (floatSource er))),
     return .simdFloat (.fmaAlternating .fmaddsub .o213 .single (← packed (floatSource er))),
     return .simdFloat (.fmaAlternating .fmaddsub .o231 .double (← packed (floatSource er))),
     return .simdFloat (.fmaAlternating .fmaddsub .o231 .single (← packed (floatSource er))),
     return .simdFloat (.fmaAlternating .fmsubadd .o132 .double (← packed (floatSource er))),
     return .simdFloat (.fmaAlternating .fmsubadd .o132 .single (← packed (floatSource er))),
     return .simdFloat (.fmaAlternating .fmsubadd .o213 .double (← packed (floatSource er))),
     return .simdFloat (.fmaAlternating .fmsubadd .o213 .single (← packed (floatSource er))),
     return .simdFloat (.fmaAlternating .fmsubadd .o231 .double (← packed (floatSource er))),
     return .simdFloat (.fmaAlternating .fmsubadd .o231 .single (← packed (floatSource er))),
     return .simdFloat (.fmaPacked .fmadd .o132 .double (← packed (floatSource er))),
     return .simdFloat (.fmaPacked .fmadd .o132 .single (← packed (floatSource er))),
     return .simdFloat (.fmaPacked .fmadd .o213 .double (← packed (floatSource er))),
     return .simdFloat (.fmaPacked .fmadd .o213 .single (← packed (floatSource er))),
     return .simdFloat (.fmaPacked .fmadd .o231 .double (← packed (floatSource er))),
     return .simdFloat (.fmaPacked .fmadd .o231 .single (← packed (floatSource er))),
     return .simdFloat (.fmaPacked .fmsub .o132 .double (← packed (floatSource er))),
     return .simdFloat (.fmaPacked .fmsub .o132 .single (← packed (floatSource er))),
     return .simdFloat (.fmaPacked .fmsub .o213 .double (← packed (floatSource er))),
     return .simdFloat (.fmaPacked .fmsub .o213 .single (← packed (floatSource er))),
     return .simdFloat (.fmaPacked .fmsub .o231 .double (← packed (floatSource er))),
     return .simdFloat (.fmaPacked .fmsub .o231 .single (← packed (floatSource er))),
     return .simdFloat (.fmaPacked .fnmadd .o132 .double (← packed (floatSource er))),
     return .simdFloat (.fmaPacked .fnmadd .o132 .single (← packed (floatSource er))),
     return .simdFloat (.fmaPacked .fnmadd .o213 .double (← packed (floatSource er))),
     return .simdFloat (.fmaPacked .fnmadd .o213 .single (← packed (floatSource er))),
     return .simdFloat (.fmaPacked .fnmadd .o231 .double (← packed (floatSource er))),
     return .simdFloat (.fmaPacked .fnmadd .o231 .single (← packed (floatSource er))),
     return .simdFloat (.fmaPacked .fnmsub .o132 .double (← packed (floatSource er))),
     return .simdFloat (.fmaPacked .fnmsub .o132 .single (← packed (floatSource er))),
     return .simdFloat (.fmaPacked .fnmsub .o213 .double (← packed (floatSource er))),
     return .simdFloat (.fmaPacked .fnmsub .o213 .single (← packed (floatSource er))),
     return .simdFloat (.fmaPacked .fnmsub .o231 .double (← packed (floatSource er))),
     return .simdFloat (.fmaPacked .fnmsub .o231 .single (← packed (floatSource er))),
     return .simdFloat (.fmaScalar .fmadd .o132 .double (← scalar (floatScalar er))),
     return .simdFloat (.fmaScalar .fmadd .o132 .single (← scalar (floatScalar er))),
     return .simdFloat (.fmaScalar .fmadd .o213 .double (← scalar (floatScalar er))),
     return .simdFloat (.fmaScalar .fmadd .o213 .single (← scalar (floatScalar er))),
     return .simdFloat (.fmaScalar .fmadd .o231 .double (← scalar (floatScalar er))),
     return .simdFloat (.fmaScalar .fmadd .o231 .single (← scalar (floatScalar er))),
     return .simdFloat (.fmaScalar .fmsub .o132 .double (← scalar (floatScalar er))),
     return .simdFloat (.fmaScalar .fmsub .o132 .single (← scalar (floatScalar er))),
     return .simdFloat (.fmaScalar .fmsub .o213 .double (← scalar (floatScalar er))),
     return .simdFloat (.fmaScalar .fmsub .o213 .single (← scalar (floatScalar er))),
     return .simdFloat (.fmaScalar .fmsub .o231 .double (← scalar (floatScalar er))),
     return .simdFloat (.fmaScalar .fmsub .o231 .single (← scalar (floatScalar er))),
     return .simdFloat (.fmaScalar .fnmadd .o132 .double (← scalar (floatScalar er))),
     return .simdFloat (.fmaScalar .fnmadd .o132 .single (← scalar (floatScalar er))),
     return .simdFloat (.fmaScalar .fnmadd .o213 .double (← scalar (floatScalar er))),
     return .simdFloat (.fmaScalar .fnmadd .o213 .single (← scalar (floatScalar er))),
     return .simdFloat (.fmaScalar .fnmadd .o231 .double (← scalar (floatScalar er))),
     return .simdFloat (.fmaScalar .fnmadd .o231 .single (← scalar (floatScalar er))),
     return .simdFloat (.fmaScalar .fnmsub .o132 .double (← scalar (floatScalar er)))]
     return .simdFloat (.fmaScalar .fnmsub .o132 .single (← scalar (floatScalar er))),
     return .simdFloat (.fmaScalar .fnmsub .o213 .double (← scalar (floatScalar er)))]
     return .simdFloat (.fmaScalar .fnmsub .o213 .single (← scalar (floatScalar er))),
     return .simdFloat (.fmaScalar .fnmsub .o231 .double (← scalar (floatScalar er)))]
     return .simdFloat (.fmaScalar .fnmsub .o231 .single (← scalar (floatScalar er))),
     return .simdInt (.binary (.pmax .signed) .b32 (← orMmx (packed vecSource))),
     return .simdInt (.binary (.pmax .signed) .b64 (← orMmx (packed vecSource))),
     return .simdInt (.binary (.pmax .signed) .b8 (← orMmx (packed vecSource))),
     return .simdInt (.binary (.pmax .unsigned) .b16 (← orMmx (packed vecSource))),
     return .simdInt (.binary (.pmax .unsigned) .b32 (← orMmx (packed vecSource))),
     return .simdInt (.binary (.pmax .unsigned) .b64 (← orMmx (packed vecSource)))]
     return .simdInt (.binary (.pmin .signed) .b32 (← orMmx (packed vecSource))),
     return .simdInt (.binary (.pmin .signed) .b64 (← orMmx (packed vecSource))),
     return .simdInt (.binary (.pmin .signed) .b8 (← orMmx (packed vecSource))),
     return .simdInt (.binary (.pmin .unsigned) .b16 (← orMmx (packed vecSource))),
     return .simdInt (.binary (.pmin .unsigned) .b32 (← orMmx (packed vecSource))),
     return .simdInt (.binary (.pmin .unsigned) .b64 (← orMmx (packed vecSource))),
     return .simdInt (.binary (.pmuldq .signed) .b64 (← orMmx (packed vecSource))),
     return .simdInt (.binary (.shiftv .rol) .b32 (← orMmx (packed vecSource))),
     return .simdInt (.binary (.shiftv .rol) .b64 (← orMmx (packed vecSource))),
     return .simdInt (.binary (.shiftv .ror) .b32 (← orMmx (packed vecSource))),
     return .simdInt (.binary (.shiftv .ror) .b64 (← orMmx (packed vecSource))),
     return .simdInt (.binary (.shiftv .sar) .b16 (← orMmx (packed vecSource))),
     return .simdInt (.binary (.shiftv .sar) .b32 (← orMmx (packed vecSource))),
     return .simdInt (.binary (.shiftv .sar) .b64 (← orMmx (packed vecSource))),
     return .simdInt (.binary (.shiftv .shl) .b16 (← orMmx (packed vecSource))),
     return .simdInt (.binary (.shiftv .shl) .b32 (← orMmx (packed vecSource))),
     return .simdInt (.binary (.shiftv .shl) .b64 (← orMmx (packed vecSource))),
     return .simdInt (.binary (.shiftv .shr) .b16 (← orMmx (packed vecSource))),
     return .simdInt (.binary (.shiftv .shr) .b32 (← orMmx (packed vecSource))),
     return .simdInt (.binary (.shiftv .shr) .b64 (← orMmx (packed vecSource))),
     return .simdInt (.binary .pmulhrs .b16 (← orMmx (packed vecSource))),
     return .simdInt (.binary .pmull .b32 (← orMmx (packed vecSource))),
     return .simdInt (.binary .pmull .b64 (← orMmx (packed vecSource))),
     return .simdInt (.binary .psign .b16 (← orMmx (packed vecSource))),
     return .simdInt (.binary .psign .b32 (← orMmx (packed vecSource))),
     return .simdInt (.binary .psign .b8 (← orMmx (packed vecSource))),
     return .simdInt (.doubleShift .left .b16 (← packed vecSource)),
     return .simdInt (.doubleShift .left .b32 (← packed vecSource)),
     return .simdInt (.doubleShift .left .b64 (← packed vecSource)),
     return .simdInt (.doubleShift .right .b16 (← packed vecSource)),
     return .simdInt (.doubleShift .right .b32 (← packed vecSource)),
     return .simdInt (.doubleShift .right .b64 (← packed vecSource)),
     return .simdInt (.horizontal .phaddd (← orMmx (packed invalid))),
     return .simdInt (.horizontal .phaddsw (← orMmx (packed invalid))),
     return .simdInt (.horizontal .phaddw (← orMmx (packed invalid))),
     return .simdInt (.horizontal .phsubd (← orMmx (packed invalid))),
     return .simdInt (.horizontal .phsubsw (← orMmx (packed invalid))),
     return .simdInt (.horizontal .phsubw (← orMmx (packed invalid))),
     return .simdInt (.phminposuw (← encoding) (← vecReg) (← vecMem)),
     return .simdInt (.pmadd .pmaddubsw (← orMmx (packed vecMem))),
     return .simdInt (.unary .pabs .b16 (← orMmx (unary vecSource))),
     return .simdInt (.unary .pabs .b32 (← orMmx (unary vecSource))),
     return .simdInt (.unary .pabs .b64 (← orMmx (unary vecSource)))]
     return .simdInt (.unary .pabs .b8 (← orMmx (unary vecSource))),
     return .simdInt (.unary .vplzcnt .b32 (← orMmx (unary vecSource))),
     return .simdInt (.unary .vplzcnt .b64 (← orMmx (unary vecSource))),
     return .simdInt (.unary .vpopcnt .b16 (← orMmx (unary vecSource))),
     return .simdInt (.unary .vpopcnt .b32 (← orMmx (unary vecSource))),
     return .simdInt (.unary .vpopcnt .b64 (← orMmx (unary vecSource))),
     return .simdInt (.unary .vpopcnt .b8 (← orMmx (unary vecSource))),
     return .simdInt (.vpdp .b16 .signed .signed .saturate (← packed vecSource)),
     return .simdInt (.vpdp .b16 .signed .signed .wrap (← packed vecSource)),
     return .simdInt (.vpdp .b16 .signed .unsigned .saturate (← packed vecSource)),
     return .simdInt (.vpdp .b16 .signed .unsigned .wrap (← packed vecSource)),
     return .simdInt (.vpdp .b16 .unsigned .signed .saturate (← packed vecSource)),
     return .simdInt (.vpdp .b16 .unsigned .signed .wrap (← packed vecSource)),
     return .simdInt (.vpdp .b16 .unsigned .unsigned .saturate (← packed vecSource)),
     return .simdInt (.vpdp .b16 .unsigned .unsigned .wrap (← packed vecSource)),
     return .simdInt (.vpdp .b8 .signed .signed .saturate (← packed vecSource)),
     return .simdInt (.vpdp .b8 .signed .signed .wrap (← packed vecSource)),
     return .simdInt (.vpdp .b8 .signed .unsigned .saturate (← packed vecSource)),
     return .simdInt (.vpdp .b8 .signed .unsigned .wrap (← packed vecSource)),
     return .simdInt (.vpdp .b8 .unsigned .signed .saturate (← packed vecSource)),
     return .simdInt (.vpdp .b8 .unsigned .signed .wrap (← packed vecSource)),
     return .simdInt (.vpdp .b8 .unsigned .unsigned .saturate (← packed vecSource)),
     return .simdInt (.vpdp .b8 .unsigned .unsigned .wrap (← packed vecSource)),
     return .simdInt (.vpmadd52 .high (← packed vecSource)),
     return .simdInt (.vpmadd52 .low (← packed vecSource)),
     return .simdMath (.binaryPacked .scalef .double (← packed (floatSource er))),
     return .simdMath (.binaryPacked .scalef .single (← packed (floatSource er))),
     return .simdMath (.binaryScalar .scalef .double (← scalar (floatScalar er))),
     return .simdMath (.binaryScalar .scalef .single (← scalar (floatScalar er))),
     return .simdMath (.fineEstimatePacked .rcp .double (← unary vecSource)),
     return .simdMath (.fineEstimatePacked .rcp .single (← unary vecSource)),
     return .simdMath (.fineEstimatePacked .rsqrt .double (← unary vecSource)),
     return .simdMath (.fineEstimatePacked .rsqrt .single (← unary vecSource)),
     return .simdMath (.fineEstimateScalar .rcp .double (← scalar vecMem)),
     return .simdMath (.fineEstimateScalar .rcp .single (← scalar vecMem)),
     return .simdMath (.fineEstimateScalar .rsqrt .double (← scalar vecMem))]
     return .simdMath (.fineEstimateScalar .rsqrt .single (← scalar vecMem)),
     return .simdMath (.unaryPacked .getexp .double (← unary (floatSource sae))),
     return .simdMath (.unaryPacked .getexp .single (← unary (floatSource sae))),
     return .simdMath (.unaryScalar .getexp .double (← scalar (floatScalar sae))),
     return .simdMath (.unaryScalar .getexp .single (← scalar (floatScalar sae))),
     return .simdMove (.movntdqa (← form (pure ())) (← vecReg) (← mem)),
     return .simdMove (.narrow (.saturate .signed) .bd (← vecDest)),
     return .simdMove (.narrow (.saturate .signed) .bq (← vecDest)),
     return .simdMove (.narrow (.saturate .signed) .bw (← vecDest)),
     return .simdMove (.narrow (.saturate .signed) .dq (← vecDest)),
     return .simdMove (.narrow (.saturate .signed) .wd (← vecDest)),
     return .simdMove (.narrow (.saturate .signed) .wq (← vecDest)),
     return .simdMove (.narrow (.saturate .unsigned) .bd (← vecDest)),
     return .simdMove (.narrow (.saturate .unsigned) .bq (← vecDest)),
     return .simdMove (.narrow (.saturate .unsigned) .bw (← vecDest)),
     return .simdMove (.narrow (.saturate .unsigned) .dq (← vecDest)),
     return .simdMove (.narrow (.saturate .unsigned) .wd (← vecDest)),
     return .simdMove (.narrow (.saturate .unsigned) .wq (← vecDest)),
     return .simdMove (.narrow .truncate .bd (← vecDest)),
     return .simdMove (.narrow .truncate .bq (← vecDest)),
     return .simdMove (.narrow .truncate .bw (← vecDest)),
     return .simdMove (.narrow .truncate .dq (← vecDest)),
     return .simdMove (.narrow .truncate .wd (← vecDest)),
     return .simdMove (.narrow .truncate .wq (← vecDest)),
     return .simdMove (.vgather .b32 .b32 (← length) (← vecReg) (← vsib) (← neededMask)),
     return .simdMove (.vgather .b32 .b64 (← length) (← vecReg) (← vsib) (← neededMask)),
     return .simdMove (.vgather .b64 .b32 (← length) (← vecReg) (← vsib) (← neededMask)),
     return .simdMove (.vgather .b64 .b64 (← length) (← vecReg) (← vsib) (← neededMask)),
     return .simdMove (.vgather .double .b32 (← length) (← vecReg) (← vsib) (← neededMask)),
     return .simdMove (.vgather .double .b64 (← length) (← vecReg) (← vsib) (← neededMask)),
     return .simdMove (.vgather .single .b32 (← length) (← vecReg) (← vsib) (← neededMask)),
     return .simdMove (.vgather .single .b64 (← length) (← vecReg) (← vsib) (← neededMask)),
     return .simdMove (.vgatherVex .b32 .b32 (← vexLength) (← vecReg) (← vsib) (← vvvvVec)),
     return .simdMove (.vgatherVex .b32 .b64 (← vexLength) (← vecReg) (← vsib) (← vvvvVec)),
     return .simdMove (.vgatherVex .b64 .b32 (← vexLength) (← vecReg) (← vsib) (← vvvvVec)),
     return .simdMove (.vgatherVex .b64 .b64 (← vexLength) (← vecReg) (← vsib) (← vvvvVec)),
     return .simdMove (.vgatherVex .double .b32 (← vexLength) (← vecReg) (← vsib) (← vvvvVec)),
     return .simdMove (.vgatherVex .double .b64 (← vexLength) (← vecReg) (← vsib) (← vvvvVec)),
     return .simdMove (.vgatherVex .single .b32 (← vexLength) (← vecReg) (← vsib) (← vvvvVec)),
     return .simdMove (.vgatherVex .single .b64 (← vexLength) (← vecReg) (← vsib) (← vvvvVec)),
     return .simdMove (.vmaskmovLoad .b32 (← vexLength) (← vecReg) (← vvvvVec) (← mem)),
     return .simdMove (.vmaskmovLoad .b64 (← vexLength) (← vecReg) (← vvvvVec) (← mem)),
     return .simdMove (.vmaskmovLoad .double (← vexLength) (← vecReg) (← vvvvVec) (← mem)),
     return .simdMove (.vmaskmovLoad .single (← vexLength) (← vecReg) (← vvvvVec) (← mem)),
     return .simdMove (.vmaskmovStore .b32 (← vexLength) (← mem) (← vvvvVec) (← vecReg)),
     return .simdMove (.vmaskmovStore .b64 (← vexLength) (← mem) (← vvvvVec) (← vecReg)),
     return .simdMove (.vmaskmovStore .double (← vexLength) (← mem) (← vvvvVec) (← vecReg))]
     return .simdMove (.vmaskmovStore .single (← vexLength) (← mem) (← vvvvVec) (← vecReg)),
     return .simdMove (.vscatter .b32 .b32 (← length) (← vsib) (← vecReg) (← neededMask)),
     return .simdMove (.vscatter .b32 .b64 (← length) (← vsib) (← vecReg) (← neededMask)),
     return .simdMove (.vscatter .b64 .b32 (← length) (← vsib) (← vecReg) (← neededMask)),
     return .simdMove (.vscatter .b64 .b64 (← length) (← vsib) (← vecReg) (← neededMask)),
     return .simdMove (.vscatter .double .b32 (← length) (← vsib) (← vecReg) (← neededMask)),
     return .simdMove (.vscatter .double .b64 (← length) (← vsib) (← vecReg) (← neededMask)),
     return .simdMove (.vscatter .single .b32 (← length) (← vsib) (← vecReg) (← neededMask)),
     return .simdMove (.vscatter .single .b64 (← length) (← vsib) (← vecReg) (← neededMask)),
     return .simdMove (.widen .signed .bd (← unary vecMem)),
     return .simdMove (.widen .signed .bq (← unary vecMem)),
     return .simdMove (.widen .signed .bw (← unary vecMem)),
     return .simdMove (.widen .signed .dq (← unary vecMem)),
     return .simdMove (.widen .signed .wd (← unary vecMem)),
     return .simdMove (.widen .signed .wq (← unary vecMem)),
     return .simdMove (.widen .unsigned .bd (← unary vecMem)),
     return .simdMove (.widen .unsigned .bq (← unary vecMem)),
     return .simdMove (.widen .unsigned .bw (← unary vecMem)),
     return .simdMove (.widen .unsigned .dq (← unary vecMem)),
     return .simdMove (.widen .unsigned .wd (← unary vecMem)),
     return .simdMove (.widen .unsigned .wq (← unary vecMem)),
     return .simdShuffle (.blendv .b32 (.legacy (← vecReg) (← vecMem))),
     return .simdShuffle (.blendv .b64 (.legacy (← vecReg) (← vecMem))),
     return .simdShuffle (.blendv .b8 (.legacy (← vecReg) (← vecMem))),
     return .simdShuffle (.pack .unsigned .dw (← orMmx (packed vecSource))),
     return .simdShuffle (.pshufb (← orMmx (packed vecMem))),
     return .simdShuffle (.vblendm .b16 (← packed vecSource)),
     return .simdShuffle (.vblendm .b32 (← packed vecSource)),
     return .simdShuffle (.vblendm .b64 (← packed vecSource)),
     return .simdShuffle (.vblendm .b8 (← packed vecSource)),
     return .simdShuffle (.vblendm .double (← packed vecSource)),
     return .simdShuffle (.vblendm .single (← packed vecSource)),
     return .simdShuffle (.vbroadcast .b16 (← unary vecMem)),
     return .simdShuffle (.vbroadcast .b32 (← unary vecMem)),
     return .simdShuffle (.vbroadcast .b64 (← unary vecMem)),
     return .simdShuffle (.vbroadcast .b8 (← unary vecMem)),
     return .simdShuffle (.vbroadcast .double (← unary vecMem)),
     return .simdShuffle (.vbroadcast .double (← unary vecMem)),
     return .simdShuffle (.vbroadcast .double (← unary vecMem)),
     return .simdShuffle (.vbroadcast .single (← unary vecMem)),
     return .simdShuffle (.vbroadcast .single (← unary vecMem)),
     return .simdShuffle (.vbroadcast .single (← unary vecMem)),
     return .simdShuffle (.vbroadcast32x2 .float (← length) (← masking) (← vecReg) (← vecMem)),
     return .simdShuffle (.vbroadcast32x2 .int (← length) (← masking) (← vecReg) (← vecMem)),
     return .simdShuffle (.vbroadcastBlock .b32 .v128 (← form masking) (← vecReg) (← mem)),
     return .simdShuffle (.vbroadcastBlock .b32 .v256 (← form masking) (← vecReg) (← mem)),
     return .simdShuffle (.vbroadcastBlock .b64 .v128 (← form masking) (← vecReg) (← mem)),
     return .simdShuffle (.vbroadcastBlock .b64 .v256 (← form masking) (← vecReg) (← mem)),
     return .simdShuffle (.vbroadcastBlock .double .v128 (← form masking) (← vecReg) (← mem)),
     return .simdShuffle (.vbroadcastBlock .double .v256 (← form masking) (← vecReg) (← mem)),
     return .simdShuffle (.vbroadcastBlock .single .v128 (← form masking) (← vecReg) (← mem)),
     return .simdShuffle (.vbroadcastBlock .single .v256 (← form masking) (← vecReg) (← mem)),
     return .simdShuffle (.vcompress .b16 (← vecDest)),
     return .simdShuffle (.vcompress .b32 (← vecDest)),
     return .simdShuffle (.vcompress .b64 (← vecDest)),
     return .simdShuffle (.vcompress .b8 (← vecDest)),
     return .simdShuffle (.vcompress .double (← vecDest)),
     return .simdShuffle (.vcompress .single (← vecDest)),
     return .simdShuffle (.vexpand .b16 (← length) (← masking) (← vecReg) (← vecMem)),
     return .simdShuffle (.vexpand .b32 (← length) (← masking) (← vecReg) (← vecMem)),
     return .simdShuffle (.vexpand .b64 (← length) (← masking) (← vecReg) (← vecMem)),
     return .simdShuffle (.vexpand .b8 (← length) (← masking) (← vecReg) (← vecMem)),
     return .simdShuffle (.vexpand .double (← length) (← masking) (← vecReg) (← vecMem)),
     return .simdShuffle (.vexpand .single (← length) (← masking) (← vecReg) (← vecMem)),
     return .simdShuffle (.vpbroadcastGpr .b16 (← length) (← masking) (← vecReg) (← vectorGpr)),
     return .simdShuffle (.vpbroadcastGpr .b32 (← length) (← masking) (← vecReg) (← vectorGpr)),
     return .simdShuffle (.vpbroadcastGpr .b64 (← length) (← masking) (← vecReg) (← vectorGpr)),
     return .simdShuffle (.vpbroadcastGpr .b8 (← length) (← masking) (← vecReg) (← vectorGpr)),
     return .simdShuffle (.vperm .vperm .b16 (← packed vecSource)),
     return .simdShuffle (.vperm .vperm .b32 (← packed vecSource)),
     return .simdShuffle (.vperm .vperm .b32 (← packed vecSource)),
     return .simdShuffle (.vperm .vperm .b64 (← packed vecSource)),
     return .simdShuffle (.vperm .vperm .b8 (← packed vecSource)),
     return .simdShuffle (.vperm .vperm .double (← packed vecSource)),
     return .simdShuffle (.vperm .vperm .single (← packed vecSource)),
     return .simdShuffle (.vperm .vperm .single (← packed vecSource)),
     return .simdShuffle (.vperm .vpermi2 .b16 (← packed vecSource)),
     return .simdShuffle (.vperm .vpermi2 .b32 (← packed vecSource)),
     return .simdShuffle (.vperm .vpermi2 .b64 (← packed vecSource)),
     return .simdShuffle (.vperm .vpermi2 .b8 (← packed vecSource)),
     return .simdShuffle (.vperm .vpermi2 .double (← packed vecSource)),
     return .simdShuffle (.vperm .vpermi2 .single (← packed vecSource)),
     return .simdShuffle (.vperm .vpermt2 .b16 (← packed vecSource)),
     return .simdShuffle (.vperm .vpermt2 .b32 (← packed vecSource)),
     return .simdShuffle (.vperm .vpermt2 .b64 (← packed vecSource)),
     return .simdShuffle (.vperm .vpermt2 .b8 (← packed vecSource)),
     return .simdShuffle (.vperm .vpermt2 .double (← packed vecSource))]
     return .simdShuffle (.vperm .vpermt2 .single (← packed vecSource)),
     return .simdShuffle (.vpermil .b32 (← packed vecSource)),
     return .simdShuffle (.vpermil .b64 (← packed vecSource)),
     return .simdShuffle (.vpmultishiftqb (← packed vecSource)),
     return .simdShuffle (.vpshufbitqmb (← maskOperands vecMem))]
     return .system (.urdmsr (← rmGpr) (← regSource)),
     return .system (.uwrmsr (← regSource) src),
     return .vmx (.invept (← regGpr) (← mem)),
     return .vmx (.invvpid (← regGpr) (← mem)),
   given [.digit 0, .only64, .memory] <| vector .np 0x0F3849  -- LDTILECFG
   given [.digit 0, .only64, .memory] <| vector .p66 0x0F3849  -- STTILECFG
   given [.digit 1] <| vector .np 0x0F38F3 [vexOrApx [.bmi1] .wig] do  -- BLSR
   given [.digit 2] <| vector .np 0x0F38F3 [vexOrApx [.bmi1] .wig] do  -- BLSMSK
   given [.digit 3] <| vector .np 0x0F38F3 [vexOrApx [.bmi1] .wig] do  -- BLSI
   given [.memory] <| vector .p66 0x0F3818 [vex [.avx] .w0] do  -- VBROADCASTSS
   given [.memory] <| vector .p66 0x0F3819 [vex256 [.avx] .w0] do  -- VBROADCASTSD
   given [.modrm 0xC0, .only64] <| vector .np 0x0F3849 [vex128 [.amxTile] .w0]  -- TILERELEASE
   given [.only64, .memory] <| vector .p66 0x0F384A [vexOrApx [.amxMovrs] .w0] do  -- TILELOADDRST1
   given [.only64, .memory] <| vector .p66 0x0F384B [vexOrApx [.amxTile] .w0] do  -- TILELOADDT1
   given [.only64, .memory] <| vector .pF2 0x0F384A [vexOrApx [.amxMovrs] .w0] do  -- TILELOADDRS
   given [.only64, .memory] <| vector .pF2 0x0F384B [vexOrApx [.amxTile] .w0] do  -- TILELOADD
   given [.only64, .memory] <| vector .pF3 0x0F384B [vexOrApx [.amxTile] .w0] do  -- TILESTORED
   given [.only64] <| vector .np 0x0F385E [vex128 [.amxTile, .amxInt8] .w0] do  -- TDPBUUD
   given [.only64] <| vector .np 0x0F386C [vex128 [.amxComplex] .w0] do  -- TCMMRLFP16PS
   given [.only64] <| vector .np 0x0F386D [evex512 [.amxAvx512] .w0 .fullMem] do  -- TCVTROWPS2PHH
   given [.only64] <| vector .p66 0x0F384A [evex512 [.amxAvx512] .w0 .fullMem] do  -- TILEMOVROW
   given [.only64] <| vector .p66 0x0F385E [vex128 [.amxTile, .amxInt8] .w0] do  -- TDPBUSD
   given [.only64] <| vector .p66 0x0F386C [vex128 [.amxComplex] .w0] do  -- TCMMIMFP16PS
   given [.only64] <| vector .p66 0x0F386D [evex512 [.amxAvx512] .w0 .fullMem] do  -- TCVTROWPS2PHL
   given [.only64] <| vector .pF2 0x0F385C [vex128 [.amxTile, .amxFp16] .w0] do  -- TDPFP16PS
   given [.only64] <| vector .pF2 0x0F385E [vex128 [.amxTile, .amxInt8] .w0] do  -- TDPBSSD
   given [.only64] <| vector .pF2 0x0F386D  -- TCVTROWPS2BF16H
   given [.only64] <| vector .pF3 0x0F384A [evex512 [.amxAvx512] .w0 .fullMem] do  -- TCVTROWD2PS
   given [.only64] <| vector .pF3 0x0F385C [vex128 [.amxTile, .amxBf16] .w0] do  -- TDPBF16PS
   given [.only64] <| vector .pF3 0x0F385E [vex128 [.amxTile, .amxInt8] .w0] do  -- TDPBSUD
   given [.only64] <| vector .pF3 0x0F386D  -- TCVTROWPS2BF16L
   given [.register, .only64] <| vector .pF2 0x0F3849 [vex128 [.amxTile] .w0] do  -- TILEZERO
   given [.register] <| vector .p66 0x0F3818 [vex [.avx2] .w0] do  -- VBROADCASTSS
   given [.register] <| vector .p66 0x0F3819 [vex256 [.avx2] .w0] do  -- VBROADCASTSD
   lenient .movbeTwoSizes <|  -- MOVBE
   op 0x0F3881 [.mandatory .p66, .has .vmx, .memory] do  -- INVVPID
   op 0x0F3882 [.mandatory .p66, .memory, .has .invpcid] do  -- INVPCID
   op 0x0F38D8 [.mandatory .pF3, .has .keyLocker, .memory, .digit 0]  -- AESENCWIDE128KL
   op 0x0F38D8 [.mandatory .pF3, .has .keyLocker, .memory, .digit 1]  -- AESDECWIDE128KL
   op 0x0F38D8 [.mandatory .pF3, .has .keyLocker, .memory, .digit 2]  -- AESENCWIDE256KL
   op 0x0F38D8 [.mandatory .pF3, .has .keyLocker, .memory, .digit 3]  -- AESDECWIDE256KL
   op 0x0F38DC [.mandatory .pF3, .has .keyLocker, .memory]  -- AESENC128KL
   op 0x0F38DC [.mandatory .pF3, .has .keyLocker, .register] do  -- LOADIWKEY
   op 0x0F38DD [.mandatory .pF3, .has .keyLocker, .memory]  -- AESDEC128KL
   op 0x0F38DE [.mandatory .pF3, .has .keyLocker, .memory]  -- AESENC256KL
   op 0x0F38DF [.mandatory .pF3, .has .keyLocker, .memory]  -- AESDEC256KL
   op 0x0F38F0 [.noRep, .has .movbe, .memory] do  -- MOVBE
   op 0x0F38F1 [.noRep, .has .movbe, .memory] do return .move (← movbeStore (← opSize)),  -- MOVBE
   op 0x0F38F5 [.mandatory .p66, .memory, .has .cetSs] do  -- WRUSS
   op 0x0F38F6 [.mandatory .np, .memory, .has .cetSs] do  -- WRSS
   op 0x0F38F6 [.mandatory .p66, .has .adx] do  -- ADCX
   op 0x0F38F6 [.mandatory .pF3, .has .adx] do  -- ADOX
   op 0x0F38F8 [.mandatory .p66, .has .movdir64b] do  -- MOVDIR64B
   op 0x0F38F8 [.mandatory .pF2, .memory, .has .enqcmd] do  -- ENQCMD
   op 0x0F38F8 [.mandatory .pF3, .memory, .has .enqcmd] do  -- ENQCMDS
   op 0x0F38F8 [.only64, .mandatory .pF2, .register, .has .userMsr] do  -- URDMSR
   op 0x0F38F8 [.only64, .mandatory .pF3, .register, .has .userMsr] do  -- UWRMSR
   op 0x0F38F9 [.mandatory .np, .has .movdiri] do  -- MOVDIRI
   op 0x0F38FA [.mandatory .pF3, .has .keyLocker, .register]  -- ENCODEKEY128
   op 0x0F38FB [.mandatory .pF3, .has .keyLocker, .register]  -- ENCODEKEY256
   op 0x0F38FC [.mandatory .np, .has .raoInt] do  -- AADD
   op 0x0F38FC [.mandatory .p66, .has .raoInt] do  -- AAND
   op 0x0F38FC [.mandatory .pF2, .has .raoInt] do  -- AOR
   op 0x0F38FC [.mandatory .pF3, .has .raoInt] do  -- AXOR
   ops 0x0F388A 2 [.only64, .noRep, .has .movrs] do  -- MOVRS
   ops 0x0F38F0 2 [.mandatory .pF2, .has .sse42] do  -- CRC32
   vector .np 0x0F3851 [vex [.avxVnniInt8] .w0, evexWhen .avx10Aux .w0 (.full 4)] do  -- VPDPBUUDS
   vector .np 0x0F3852 [evexWhen .avx10v2 .w0 (.full 4)] do  -- VDPPHPS
   vector .np 0x0F3874 [evexWhen .avx10Aux .w0 (.full 2)] do  -- VCVTBIASPH2BF8
   vector .np 0x0F38C8 [sse [.sha]] do  -- SHA1NEXTE
   vector .np 0x0F38C9 [sse [.sha]] do  -- SHA1MSG1
   vector .np 0x0F38CA [sse [.sha]] do  -- SHA1MSG2
   vector .np 0x0F38CB [sse [.sha]] do  -- SHA256RNDS2
   vector .np 0x0F38CC [sse [.sha]] do  -- SHA256MSG1
   vector .np 0x0F38CD [sse [.sha]] do  -- SHA256MSG2
   vector .np 0x0F38D3 [vex [.avxVnniInt16] .w0, evexWhen .avx10Aux .w0 (.full 4)] do  -- VPDPWUUDS
   vector .np 0x0F38DA [vex128 [.sm3, .avx] .w0] do  -- VSM3MSG1
   vector .np 0x0F38F2 [vexOrApx [.bmi1] .wig] do  -- ANDN
   vector .np 0x0F38F5 [vexOrApx [.bmi2] .wig] do  -- BZHI
   vector .np 0x0F38F7 [vexOrApx [.bmi1] .wig] do  -- BEXTR
   vector .p66 0x0F3801 [sinceSsse3] do  -- PHADDW
   vector .p66 0x0F3802 [sinceSsse3] do  -- PHADDD
   vector .p66 0x0F3803 [sinceSsse3] do  -- PHADDSW
   vector .p66 0x0F3804 [sinceSsse3, evexBw] do  -- PMADDUBSW
   vector .p66 0x0F3805 [sinceSsse3] do  -- PHSUBW
   vector .p66 0x0F3806 [sinceSsse3] do  -- PHSUBD
   vector .p66 0x0F3807 [sinceSsse3] do  -- PHSUBSW
   vector .p66 0x0F3808 [sinceSsse3] do  -- PSIGNB
   vector .p66 0x0F3809 [sinceSsse3] do  -- PSIGNW
   vector .p66 0x0F380A [sinceSsse3] do  -- PSIGND
   vector .p66 0x0F380B [sinceSsse3, evexBw] do  -- PMULHRSW
   vector .p66 0x0F380C [vex [.avx] .w0, evex32] do  -- VPERMILPS
   vector .p66 0x0F380D [vex [.avx] .w0, evex64] do  -- VPERMILPD
   vector .p66 0x0F380E [vex [.avx] .w0] do  -- VTESTPS
   vector .p66 0x0F380F [vex [.avx] .w0] do  -- VTESTPD
   vector .p66 0x0F3810 [sse [.sse41]] do  -- PBLENDVB
   vector .p66 0x0F3811 [evex [.avx512bw] .w1 .fullMem] do  -- VPSRAVW
   vector .p66 0x0F3812 [evex [.avx512bw] .w1 .fullMem] do  -- VPSLLVW
   vector .p66 0x0F3813 [vex [.f16c] .w0, evex [] .w0 .halfMem] do  -- VCVTPH2PS
   vector .p66 0x0F3814 [evex32] do  -- VPRORVD
   vector .p66 0x0F3814 [evex64] do  -- VPRORVQ
   vector .p66 0x0F3814 [sse [.sse41]] do  -- BLENDVPS
   vector .p66 0x0F3815 [evex32] do  -- VPROLVD
   vector .p66 0x0F3815 [evex64] do  -- VPROLVQ
   vector .p66 0x0F3815 [sse [.sse41]] do  -- BLENDVPD
   vector .p66 0x0F3816 [evex256Up [] .w0 (.full 4)] do  -- VPERMPS
   vector .p66 0x0F3816 [evex256Up [] .w1 (.full 8)] do  -- VPERMPD
   vector .p66 0x0F3816 [vex256 [.avx2] .w0] do  -- VPERMPS
   vector .p66 0x0F3817 [sse [.sse41], vexAvx] do  -- PTEST
   vector .p66 0x0F3818 [evex [] .w0 (.bytes 4)] do  -- VBROADCASTSS
   vector .p66 0x0F3819 [evex256Up [.avx512dq] .w0 (.bytes 8)] do  -- VBROADCASTF32X2
   vector .p66 0x0F3819 [evex256Up [] .w1 (.bytes 8)] do  -- VBROADCASTSD
   vector .p66 0x0F381A  -- VBROADCASTF128 VBROADCASTF64X2
   vector .p66 0x0F381A [evex256Up [] .w0 (.bytes 16)] do  -- VBROADCASTF32X4
   vector .p66 0x0F381B [evex512 [.avx512dq] .w0 (.bytes 32)] do  -- VBROADCASTF32X8
   vector .p66 0x0F381B [evex512 [] .w1 (.bytes 32)] do  -- VBROADCASTF64X4
   vector .p66 0x0F381C [sinceSsse3, evexBw] do  -- PABSB
   vector .p66 0x0F381D [sinceSsse3, evexBw] do  -- PABSW
   vector .p66 0x0F381E [sinceSsse3, evex32] do  -- PABSD
   vector .p66 0x0F381F [evex64] do  -- VPABSQ
   vector .p66 0x0F3821 [sinceSse41, evex [] .wig .quarterMem] do  -- PMOVSXBD
   vector .p66 0x0F3822 [sinceSse41, evex [] .wig .eighthMem] do  -- PMOVSXBQ
   vector .p66 0x0F3823 [sinceSse41, evex [] .wig .halfMem] do  -- PMOVSXWD
   vector .p66 0x0F3824 [sinceSse41, evex [] .wig .quarterMem] do  -- PMOVSXWQ
   vector .p66 0x0F3825 [sinceSse41, evex [] .w0 .halfMem] do  -- PMOVSXDQ
   vector .p66 0x0F3826 [evex [.avx512bw] .w0 .fullMem] do  -- VPTESTMB
   vector .p66 0x0F3826 [evex [.avx512bw] .w1 .fullMem] do  -- VPTESTMW
   vector .p66 0x0F3827 [evex32] do  -- VPTESTMD
   vector .p66 0x0F3827 [evex64] do  -- VPTESTMQ
   vector .p66 0x0F3828 [sinceSse41, evex64] do  -- PMULDQ
   vector .p66 0x0F3829 [evex64] do  -- VPCMPEQQ
   vector .p66 0x0F3829 [sinceSse41] do  -- PCMPEQQ
   vector .p66 0x0F382A [sinceSse41, evex [] .w0 .fullMem] do  -- MOVNTDQA
   vector .p66 0x0F382B [sinceSse41, evex [.avx512bw] .w0 (.full 4)] do  -- PACKUSDW
   vector .p66 0x0F382C [evex32] do  -- VSCALEFPS
   vector .p66 0x0F382C [evex64] do  -- VSCALEFPD
   vector .p66 0x0F382C [vex [.avx] .w0] do  -- VMASKMOVPS
   vector .p66 0x0F382D [evexScalar32] do  -- VSCALEFSS
   vector .p66 0x0F382D [evexScalar64] do  -- VSCALEFSD
   vector .p66 0x0F382D [vex [.avx] .w0] do  -- VMASKMOVPD
   vector .p66 0x0F382E [vex [.avx] .w0] do  -- VMASKMOVPS
   vector .p66 0x0F382F [vex [.avx] .w0] do  -- VMASKMOVPD
   vector .p66 0x0F3831 [sinceSse41, evex [] .wig .quarterMem] do  -- PMOVZXBD
   vector .p66 0x0F3832 [sinceSse41, evex [] .wig .eighthMem] do  -- PMOVZXBQ
   vector .p66 0x0F3833 [sinceSse41, evex [] .wig .halfMem] do  -- PMOVZXWD
   vector .p66 0x0F3834 [sinceSse41, evex [] .wig .quarterMem] do  -- PMOVZXWQ
   vector .p66 0x0F3835 [sinceSse41, evex [] .w0 .halfMem] do  -- PMOVZXDQ
   vector .p66 0x0F3836 [evex256Up [] .w0 (.full 4)] do  -- VPERMD
   vector .p66 0x0F3836 [evex256Up [] .w1 (.full 8)] do  -- VPERMQ
   vector .p66 0x0F3836 [vex256 [.avx2] .w0] do  -- VPERMD
   vector .p66 0x0F3837 [evex64] do  -- VPCMPGTQ
   vector .p66 0x0F3837 [sse [.sse42], vexInt .wig] do  -- PCMPGTQ
   vector .p66 0x0F3838 [sinceSse41, evexBw] do  -- PMINSB
   vector .p66 0x0F3839 [evex64] do  -- VPMINSQ
   vector .p66 0x0F3839 [sinceSse41, evex32] do  -- PMINSD
   vector .p66 0x0F383A [sinceSse41, evexBw] do  -- PMINUW
   vector .p66 0x0F383B [evex64] do  -- VPMINUQ
   vector .p66 0x0F383B [sinceSse41, evex32] do  -- PMINUD
   vector .p66 0x0F383C [sinceSse41, evexBw] do  -- PMAXSB
   vector .p66 0x0F383D [evex64] do  -- VPMAXSQ
   vector .p66 0x0F383D [sinceSse41, evex32] do  -- PMAXSD
   vector .p66 0x0F383E [sinceSse41, evexBw] do  -- PMAXUW
   vector .p66 0x0F383F [evex64] do  -- VPMAXUQ
   vector .p66 0x0F383F [sinceSse41, evex32] do  -- PMAXUD
   vector .p66 0x0F3840 [evex [.avx512dq] .w1 (.full 8)] do  -- VPMULLQ
   vector .p66 0x0F3841 [sse [.sse41], vexAvx128] do  -- PHMINPOSUW
   vector .p66 0x0F3842 [evex32] do  -- VGETEXPPS
   vector .p66 0x0F3842 [evex64] do  -- VGETEXPPD
   vector .p66 0x0F3843 [evexScalar32] do  -- VGETEXPSS
   vector .p66 0x0F3843 [evexScalar64] do  -- VGETEXPSD
   vector .p66 0x0F3844 [evex [.avx512cd] .w0 (.full 4)] do  -- VPLZCNTD
   vector .p66 0x0F3844 [evex [.avx512cd] .w1 (.full 8)] do  -- VPLZCNTQ
   vector .p66 0x0F3845 [vex [.avx2] .w0, evex32] do  -- VPSRLVD
   vector .p66 0x0F3845 [vex [.avx2] .w1, evex64] do  -- VPSRLVQ
   vector .p66 0x0F3846 [evex64] do  -- VPSRAVQ
   vector .p66 0x0F3846 [vex [.avx2] .w0, evex32] do  -- VPSRAVD
   vector .p66 0x0F3847 [vex [.avx2] .w0, evex32] do  -- VPSLLVD
   vector .p66 0x0F3847 [vex [.avx2] .w1, evex64] do  -- VPSLLVQ
   vector .p66 0x0F384C [evex32] do  -- VRCP14PS
   vector .p66 0x0F384C [evex64] do  -- VRCP14PD
   vector .p66 0x0F384D [evexScalar32] do  -- VRCP14SS
   vector .p66 0x0F384D [evexScalar64] do  -- VRCP14SD
   vector .p66 0x0F384E [evex32] do  -- VRSQRT14PS
   vector .p66 0x0F384E [evex64] do  -- VRSQRT14PD
   vector .p66 0x0F384F [evexScalar32] do  -- VRSQRT14SS
   vector .p66 0x0F384F [evexScalar64] do  -- VRSQRT14SD
   vector .p66 0x0F3850 [vex [.avxVnni] .w0, evex [.avx512vnni] .w0 (.full 4)] do  -- VPDPBUSD
   vector .p66 0x0F3851 [vex [.avxVnni] .w0, evex [.avx512vnni] .w0 (.full 4)] do  -- VPDPBUSDS
   vector .p66 0x0F3852 [vex [.avxVnni] .w0, evex [.avx512vnni] .w0 (.full 4)] do  -- VPDPWSSD
   vector .p66 0x0F3853 [vex [.avxVnni] .w0, evex [.avx512vnni] .w0 (.full 4)] do  -- VPDPWSSDS
   vector .p66 0x0F3854 [evex [.avx512bitalg] .w0 .fullMem] do  -- VPOPCNTB
   vector .p66 0x0F3854 [evex [.avx512bitalg] .w1 .fullMem] do  -- VPOPCNTW
   vector .p66 0x0F3855 [evex [.avx512vpopcntdq] .w0 (.full 4)] do  -- VPOPCNTD
   vector .p66 0x0F3855 [evex [.avx512vpopcntdq] .w1 (.full 8)] do  -- VPOPCNTQ
   vector .p66 0x0F3858 [vex [.avx2] .w0, evex [] .w0 (.bytes 4)] do  -- VPBROADCASTD
   vector .p66 0x0F3859 [evex [.avx512dq] .w0 (.bytes 8)] do  -- VBROADCASTI32X2
   vector .p66 0x0F3859 [vex [.avx2] .w0, evex [] .w1 (.bytes 8)] do  -- VPBROADCASTQ
   vector .p66 0x0F385A  -- VBROADCASTI128 VBROADCASTI64X2
   vector .p66 0x0F385A [evex256Up [] .w0 (.bytes 16)] do  -- VBROADCASTI32X4
   vector .p66 0x0F385B [evex512 [.avx512dq] .w0 (.bytes 32)] do  -- VBROADCASTI32X8
   vector .p66 0x0F385B [evex512 [] .w1 (.bytes 32)] do  -- VBROADCASTI64X4
   vector .p66 0x0F3862 [evex [.avx512vbmi2] .w1 (.bytes 2)] do  -- VPEXPANDW
   vector .p66 0x0F3863 [evex [.avx512vbmi2] .w0 (.bytes 1)] do  -- VPCOMPRESSB
   vector .p66 0x0F3863 [evex [.avx512vbmi2] .w1 (.bytes 2)] do  -- VPCOMPRESSW
   vector .p66 0x0F3864 [evex32] do  -- VPBLENDMD
   vector .p66 0x0F3864 [evex64] do  -- VPBLENDMQ
   vector .p66 0x0F3865 [evex32] do  -- VBLENDMPS
   vector .p66 0x0F3865 [evex64] do  -- VBLENDMPD
   vector .p66 0x0F3866 [evex [.avx512bw] .w0 .fullMem] do  -- VPBLENDMB
   vector .p66 0x0F3866 [evex [.avx512bw] .w1 .fullMem] do  -- VPBLENDMW
   vector .p66 0x0F3867 [evexWhen .avx10Aux .w0 (.full 4)] do  -- VCVT2PS2PHX
   vector .p66 0x0F3871 [evex [.avx512vbmi2] .w0 (.full 4)] do  -- VPSHLDVD
   vector .p66 0x0F3871 [evex [.avx512vbmi2] .w1 (.full 8)] do  -- VPSHLDVQ
   vector .p66 0x0F3872 [evex [.avx512vbmi2] .w1 .fullMem] do  -- VPSHRDVW
   vector .p66 0x0F3873 [evex [.avx512vbmi2] .w0 (.full 4)] do  -- VPSHRDVD
   vector .p66 0x0F3873 [evex [.avx512vbmi2] .w1 (.full 8)] do  -- VPSHRDVQ
   vector .p66 0x0F3875 [evex [.avx512bw] .w1 .fullMem] do  -- VPERMI2W
   vector .p66 0x0F3875 [evex [.avx512vbmi] .w0 .fullMem] do  -- VPERMI2B
   vector .p66 0x0F3876 [evex32] do  -- VPERMI2D
   vector .p66 0x0F3876 [evex64] do  -- VPERMI2Q
   vector .p66 0x0F3877 [evex32] do  -- VPERMI2PS
   vector .p66 0x0F3877 [evex64] do  -- VPERMI2PD
   vector .p66 0x0F3878 [vex [.avx2] .w0, evex [.avx512bw] .w0 (.bytes 1)] do  -- VPBROADCASTB
   vector .p66 0x0F3879 [vex [.avx2] .w0, evex [.avx512bw] .w0 (.bytes 2)] do  -- VPBROADCASTW
   vector .p66 0x0F387A [evex [.avx512bw] .w0 .unscaled] do  -- VPBROADCASTB
   vector .p66 0x0F387B [evex [.avx512bw] .w0 .unscaled] do  -- VPBROADCASTW
   vector .p66 0x0F387C [evex [] .size32 .unscaled] do  -- VPBROADCASTD
   vector .p66 0x0F387C [evex [] .size64 .unscaled] do  -- VPBROADCASTQ
   vector .p66 0x0F387D [evex [.avx512bw] .w1 .fullMem] do  -- VPERMT2W
   vector .p66 0x0F387D [evex [.avx512vbmi] .w0 .fullMem] do  -- VPERMT2B
   vector .p66 0x0F387E [evex32] do  -- VPERMT2D
   vector .p66 0x0F387E [evex64] do  -- VPERMT2Q
   vector .p66 0x0F387F [evex32] do  -- VPERMT2PS
   vector .p66 0x0F387F [evex64] do  -- VPERMT2PD
   vector .p66 0x0F3883 [evex [.avx512vbmi] .w1 (.full 8)] do  -- VPMULTISHIFTQB
   vector .p66 0x0F3888 [evex [] .w0 (.bytes 4)] do  -- VEXPANDPS
   vector .p66 0x0F3888 [evex [] .w1 (.bytes 8)] do  -- VEXPANDPD
   vector .p66 0x0F3889 [evex [] .w0 (.bytes 4)] do  -- VPEXPANDD
   vector .p66 0x0F3889 [evex [] .w1 (.bytes 8)] do  -- VPEXPANDQ
   vector .p66 0x0F388A [evex [] .w0 (.bytes 4)] do  -- VCOMPRESSPS
   vector .p66 0x0F388A [evex [] .w1 (.bytes 8)] do  -- VCOMPRESSPD
   vector .p66 0x0F388B [evex [] .w0 (.bytes 4)] do  -- VPCOMPRESSD
   vector .p66 0x0F388B [evex [] .w1 (.bytes 8)] do  -- VPCOMPRESSQ
   vector .p66 0x0F388C [vex [.avx2] .w0] do  -- VPMASKMOVD
   vector .p66 0x0F388C [vex [.avx2] .w1] do  -- VPMASKMOVQ
   vector .p66 0x0F388D [evex [.avx512bw] .w1 .fullMem] do  -- VPERMW
   vector .p66 0x0F388D [evex [.avx512vbmi] .w0 .fullMem] do  -- VPERMB
   vector .p66 0x0F388E [vex [.avx2] .w0] do  -- VPMASKMOVD
   vector .p66 0x0F388E [vex [.avx2] .w1] do  -- VPMASKMOVQ
   vector .p66 0x0F388F [evex [.avx512bitalg] .w0 .fullMem] do  -- VPSHUFBITQMB
   vector .p66 0x0F3890 [evex [] .w0 (.bytes 4)] do  -- VPGATHERDD
   vector .p66 0x0F3890 [evex [] .w1 (.bytes 8)] do  -- VPGATHERDQ
   vector .p66 0x0F3890 [vex [.avx2] .w1] do  -- VPGATHERDQ
   vector .p66 0x0F3891 [evex [] .w0 (.bytes 4)] do  -- VPGATHERQD
   vector .p66 0x0F3891 [evex [] .w1 (.bytes 8)] do  -- VPGATHERQQ
   vector .p66 0x0F3891 [vex [.avx2] .w0] do  -- VPGATHERQD
   vector .p66 0x0F3891 [vex [.avx2] .w1] do  -- VPGATHERQQ
   vector .p66 0x0F3892 [evex [] .w0 (.bytes 4)] do  -- VGATHERDPS
   vector .p66 0x0F3892 [evex [] .w1 (.bytes 8)] do  -- VGATHERDPD
   vector .p66 0x0F3892 [vex [.avx2] .w0] do  -- VGATHERDPS
   vector .p66 0x0F3892 [vex [.avx2] .w1] do  -- VGATHERDPD
   vector .p66 0x0F3893 [evex [] .w0 (.bytes 4)] do  -- VGATHERQPS
   vector .p66 0x0F3893 [evex [] .w1 (.bytes 8)] do  -- VGATHERQPD
   vector .p66 0x0F3893 [vex [.avx2] .w0] do  -- VGATHERQPS
   vector .p66 0x0F3893 [vex [.avx2] .w1] do  -- VGATHERQPD
   vector .p66 0x0F3896 [vex [.avx, .fma] .w0, evex32] do  -- VFMADDSUB132PS
   vector .p66 0x0F3896 [vex [.avx, .fma] .w1, evex64] do  -- VFMADDSUB132PD
   vector .p66 0x0F3897 [vex [.avx, .fma] .w0, evex32] do  -- VFMSUBADD132PS
   vector .p66 0x0F3897 [vex [.avx, .fma] .w1, evex64] do  -- VFMSUBADD132PD
   vector .p66 0x0F3898 [vex [.avx, .fma] .w0, evex32] do  -- VFMADD132PS
   vector .p66 0x0F3898 [vex [.avx, .fma] .w1, evex64] do  -- VFMADD132PD
   vector .p66 0x0F3899 [vex [.avx, .fma] .w0, evexScalar32] do  -- VFMADD132SS
   vector .p66 0x0F3899 [vex [.avx, .fma] .w1, evexScalar64] do  -- VFMADD132SD
   vector .p66 0x0F389A [vex [.avx, .fma] .w0, evex32] do  -- VFMSUB132PS
   vector .p66 0x0F389A [vex [.avx, .fma] .w1, evex64] do  -- VFMSUB132PD
   vector .p66 0x0F389B [vex [.avx, .fma] .w0, evexScalar32] do  -- VFMSUB132SS
   vector .p66 0x0F389B [vex [.avx, .fma] .w1, evexScalar64] do  -- VFMSUB132SD
   vector .p66 0x0F389C [vex [.avx, .fma] .w0, evex32] do  -- VFNMADD132PS
   vector .p66 0x0F389C [vex [.avx, .fma] .w1, evex64] do  -- VFNMADD132PD
   vector .p66 0x0F389D [vex [.avx, .fma] .w0, evexScalar32] do  -- VFNMADD132SS
   vector .p66 0x0F389D [vex [.avx, .fma] .w1, evexScalar64] do  -- VFNMADD132SD
   vector .p66 0x0F389E [vex [.avx, .fma] .w0, evex32] do  -- VFNMSUB132PS
   vector .p66 0x0F389E [vex [.avx, .fma] .w1, evex64] do  -- VFNMSUB132PD
   vector .p66 0x0F389F [vex [.avx, .fma] .w0, evexScalar32] do  -- VFNMSUB132SS
   vector .p66 0x0F389F [vex [.avx, .fma] .w1, evexScalar64] do  -- VFNMSUB132SD
   vector .p66 0x0F38A0 [evex [] .w1 (.bytes 8)] do  -- VPSCATTERDQ
   vector .p66 0x0F38A1 [evex [] .w0 (.bytes 4)] do  -- VPSCATTERQD
   vector .p66 0x0F38A1 [evex [] .w1 (.bytes 8)] do  -- VPSCATTERQQ
   vector .p66 0x0F38A2 [evex [] .w0 (.bytes 4)] do  -- VSCATTERDPS
   vector .p66 0x0F38A2 [evex [] .w1 (.bytes 8)] do  -- VSCATTERDPD
   vector .p66 0x0F38A3 [evex [] .w0 (.bytes 4)] do  -- VSCATTERQPS
   vector .p66 0x0F38A3 [evex [] .w1 (.bytes 8)] do  -- VSCATTERQPD
   vector .p66 0x0F38A6 [vex [.avx, .fma] .w0, evex32] do  -- VFMADDSUB213PS
   vector .p66 0x0F38A6 [vex [.avx, .fma] .w1, evex64] do  -- VFMADDSUB213PD
   vector .p66 0x0F38A7 [vex [.avx, .fma] .w0, evex32] do  -- VFMSUBADD213PS
   vector .p66 0x0F38A7 [vex [.avx, .fma] .w1, evex64] do  -- VFMSUBADD213PD
   vector .p66 0x0F38A8 [vex [.avx, .fma] .w0, evex32] do  -- VFMADD213PS
   vector .p66 0x0F38A8 [vex [.avx, .fma] .w1, evex64] do  -- VFMADD213PD
   vector .p66 0x0F38A9 [vex [.avx, .fma] .w0, evexScalar32] do  -- VFMADD213SS
   vector .p66 0x0F38A9 [vex [.avx, .fma] .w1, evexScalar64] do  -- VFMADD213SD
   vector .p66 0x0F38AA [vex [.avx, .fma] .w0, evex32] do  -- VFMSUB213PS
   vector .p66 0x0F38AA [vex [.avx, .fma] .w1, evex64] do  -- VFMSUB213PD
   vector .p66 0x0F38AB [vex [.avx, .fma] .w0, evexScalar32] do  -- VFMSUB213SS
   vector .p66 0x0F38AB [vex [.avx, .fma] .w1, evexScalar64] do  -- VFMSUB213SD
   vector .p66 0x0F38AC [vex [.avx, .fma] .w0, evex32] do  -- VFNMADD213PS
   vector .p66 0x0F38AC [vex [.avx, .fma] .w1, evex64] do  -- VFNMADD213PD
   vector .p66 0x0F38AD [vex [.avx, .fma] .w0, evexScalar32] do  -- VFNMADD213SS
   vector .p66 0x0F38AD [vex [.avx, .fma] .w1, evexScalar64] do  -- VFNMADD213SD
   vector .p66 0x0F38AE [vex [.avx, .fma] .w0, evex32] do  -- VFNMSUB213PS
   vector .p66 0x0F38AE [vex [.avx, .fma] .w1, evex64] do  -- VFNMSUB213PD
   vector .p66 0x0F38AF [vex [.avx, .fma] .w0, evexScalar32] do  -- VFNMSUB213SS
   vector .p66 0x0F38AF [vex [.avx, .fma] .w1, evexScalar64] do  -- VFNMSUB213SD
   vector .p66 0x0F38B0 [vex [.avxNeConvert] .w0] do  -- VCVTNEEPH2PS
   vector .p66 0x0F38B1 [vex [.avxNeConvert] .w0] do  -- VBCSTNESH2PS
   vector .p66 0x0F38B4 [vex [.avxIfma] .w1, evex [.avx512ifma] .w1 (.full 8)] do  -- VPMADD52LUQ
   vector .p66 0x0F38B5 [vex [.avxIfma] .w1, evex [.avx512ifma] .w1 (.full 8)] do  -- VPMADD52HUQ
   vector .p66 0x0F38B6 [vex [.avx, .fma] .w0, evex32] do  -- VFMADDSUB231PS
   vector .p66 0x0F38B6 [vex [.avx, .fma] .w1, evex64] do  -- VFMADDSUB231PD
   vector .p66 0x0F38B7 [vex [.avx, .fma] .w0, evex32] do  -- VFMSUBADD231PS
   vector .p66 0x0F38B7 [vex [.avx, .fma] .w1, evex64] do  -- VFMSUBADD231PD
   vector .p66 0x0F38B8 [vex [.avx, .fma] .w0, evex32] do  -- VFMADD231PS
   vector .p66 0x0F38B8 [vex [.avx, .fma] .w1, evex64] do  -- VFMADD231PD
   vector .p66 0x0F38B9 [vex [.avx, .fma] .w0, evexScalar32] do  -- VFMADD231SS
   vector .p66 0x0F38B9 [vex [.avx, .fma] .w1, evexScalar64] do  -- VFMADD231SD
   vector .p66 0x0F38BA [vex [.avx, .fma] .w0, evex32] do  -- VFMSUB231PS
   vector .p66 0x0F38BA [vex [.avx, .fma] .w1, evex64] do  -- VFMSUB231PD
   vector .p66 0x0F38BB [vex [.avx, .fma] .w0, evexScalar32] do  -- VFMSUB231SS
   vector .p66 0x0F38BB [vex [.avx, .fma] .w1, evexScalar64] do  -- VFMSUB231SD
   vector .p66 0x0F38BC [vex [.avx, .fma] .w0, evex32] do  -- VFNMADD231PS
   vector .p66 0x0F38BC [vex [.avx, .fma] .w1, evex64] do  -- VFNMADD231PD
   vector .p66 0x0F38BD [vex [.avx, .fma] .w0, evexScalar32] do  -- VFNMADD231SS
   vector .p66 0x0F38BD [vex [.avx, .fma] .w1, evexScalar64] do  -- VFNMADD231SD
   vector .p66 0x0F38BE [vex [.avx, .fma] .w0, evex32] do  -- VFNMSUB231PS
   vector .p66 0x0F38BE [vex [.avx, .fma] .w1, evex64] do  -- VFNMSUB231PD
   vector .p66 0x0F38BF [vex [.avx, .fma] .w0, evexScalar32] do  -- VFNMSUB231SS
   vector .p66 0x0F38BF [vex [.avx, .fma] .w1, evexScalar64] do  -- VFNMSUB231SD
   vector .p66 0x0F38C4 [evex [.avx512cd] .w1 (.full 8)] do  -- VPCONFLICTQ
   vector .p66 0x0F38CF  -- GF2P8MULB
   vector .p66 0x0F38D2 [vex [.avxVnniInt16] .w0, evexWhen .avx10Aux .w0 (.full 4)] do  -- VPDPWUSD
   vector .p66 0x0F38D3 [vex [.avxVnniInt16] .w0, evexWhen .avx10Aux .w0 (.full 4)] do  -- VPDPWUSDS
   vector .p66 0x0F38DA [vex128 [.sm3, .avx] .w0] do  -- VSM3MSG2
   vector .p66 0x0F38DB [sse [.aes], vex128 [.aes, .avx] .wig] do  -- AESIMC
   vector .p66 0x0F38DC  -- AESENC
   vector .p66 0x0F38DD  -- AESENCLAST
   vector .p66 0x0F38DE  -- AESDEC
   vector .p66 0x0F38DF  -- AESDECLAST
   vector .p66 0x0F38F7 [vexOrApx [.bmi2] .wig] do  -- SHLX
   vector .pF2 0x0F3850 [vex [.avxVnniInt8] .w0, evexWhen .avx10Aux .w0 (.full 4)] do  -- VPDPBSSD
   vector .pF2 0x0F3851 [vex [.avxVnniInt8] .w0, evexWhen .avx10Aux .w0 (.full 4)] do  -- VPDPBSSDS
   vector .pF2 0x0F3868 [evex [.avx512vp2intersect] .w0 (.full 4)] do  -- VP2INTERSECTD
   vector .pF2 0x0F3868 [evex [.avx512vp2intersect] .w1 (.full 8)] do  -- VP2INTERSECTQ
   vector .pF2 0x0F3872 [evex [.avx512bf16] .w0 (.full 4)] do  -- VCVTNE2PS2BF16
   vector .pF2 0x0F3874 [evexWhen .avx10Aux .w0 (.full 2)] do  -- VCVT2PH2BF8
   vector .pF2 0x0F38B0 [vex [.avxNeConvert] .w0] do  -- VCVTNEOBF162PS
   vector .pF2 0x0F38CB [vex256 [.sha512, .avx] .w0] do  -- VSHA512RNDS2
   vector .pF2 0x0F38CC [vex256 [.sha512, .avx] .w0] do  -- VSHA512MSG1
   vector .pF2 0x0F38CD [vex256 [.sha512, .avx] .w0] do  -- VSHA512MSG2
   vector .pF2 0x0F38DA [vex [.sm4, .avx] .w0, evex [.sm4, .avx10] .w0 .fullMem] do  -- VSM4RNDS4
   vector .pF2 0x0F38F5 [vexOrApx [.bmi2] .wig] do  -- PDEP
   vector .pF2 0x0F38F6 [vexOrApx [.bmi2] .wig] do  -- MULX
   vector .pF2 0x0F38F7 [vexOrApx [.bmi2] .wig] do  -- SHRX
   vector .pF3 0x0F3810 [evex [.avx512bw] .w0 .halfMem] do  -- VPMOVUSWB
   vector .pF3 0x0F3811 [evex [] .w0 .quarterMem] do  -- VPMOVUSDB
   vector .pF3 0x0F3812 [evex [] .w0 .eighthMem] do  -- VPMOVUSQB
   vector .pF3 0x0F3813 [evex [] .w0 .halfMem] do  -- VPMOVUSDW
   vector .pF3 0x0F3814 [evex [] .w0 .quarterMem] do  -- VPMOVUSQW
   vector .pF3 0x0F3815 [evex [] .w0 .halfMem] do  -- VPMOVUSQD
   vector .pF3 0x0F3820 [evex [.avx512bw] .w0 .halfMem] do  -- VPMOVSWB
   vector .pF3 0x0F3821 [evex [] .w0 .quarterMem] do  -- VPMOVSDB
   vector .pF3 0x0F3822 [evex [] .w0 .eighthMem] do  -- VPMOVSQB
   vector .pF3 0x0F3823 [evex [] .w0 .halfMem] do  -- VPMOVSDW
   vector .pF3 0x0F3824 [evex [] .w0 .quarterMem] do  -- VPMOVSQW
   vector .pF3 0x0F3825 [evex [] .w0 .halfMem] do  -- VPMOVSQD
   vector .pF3 0x0F3826 [evex [.avx512bw] .w0 .fullMem] do  -- VPTESTNMB
   vector .pF3 0x0F3826 [evex [.avx512bw] .w1 .fullMem] do  -- VPTESTNMW
   vector .pF3 0x0F3827 [evex32] do  -- VPTESTNMD
   vector .pF3 0x0F3827 [evex64] do  -- VPTESTNMQ
   vector .pF3 0x0F3828 [evex [.avx512bw] .w0 .fullMem] do  -- VPMOVM2B
   vector .pF3 0x0F3828 [evex [.avx512bw] .w1 .fullMem] do  -- VPMOVM2W
   vector .pF3 0x0F3829 [evex [.avx512bw] .w0 .fullMem] do  -- VPMOVB2M
   vector .pF3 0x0F3829 [evex [.avx512bw] .w1 .fullMem] do  -- VPMOVW2M
   vector .pF3 0x0F382A [evex [.avx512cd] .w1 .fullMem] do  -- VPBROADCASTMB2Q
   vector .pF3 0x0F3830 [evex [.avx512bw] .w0 .halfMem] do  -- VPMOVWB
   vector .pF3 0x0F3831 [evex [] .w0 .quarterMem] do  -- VPMOVDB
   vector .pF3 0x0F3832 [evex [] .w0 .eighthMem] do  -- VPMOVQB
   vector .pF3 0x0F3833 [evex [] .w0 .halfMem] do  -- VPMOVDW
   vector .pF3 0x0F3834 [evex [] .w0 .quarterMem] do  -- VPMOVQW
   vector .pF3 0x0F3835 [evex [] .w0 .halfMem] do  -- VPMOVQD
   vector .pF3 0x0F3838 [evex [.avx512dq] .w0 (.full 4)] do  -- VPMOVM2D
   vector .pF3 0x0F3838 [evex [.avx512dq] .w1 (.full 8)] do  -- VPMOVM2Q
   vector .pF3 0x0F3839 [evex [.avx512dq] .w0 (.full 4)] do  -- VPMOVD2M
   vector .pF3 0x0F3839 [evex [.avx512dq] .w1 (.full 8)] do  -- VPMOVQ2M
   vector .pF3 0x0F383A [evex [.avx512cd] .w0 .fullMem] do  -- VPBROADCASTMW2D
   vector .pF3 0x0F3850 [vex [.avxVnniInt8] .w0, evexWhen .avx10Aux .w0 (.full 4)] do  -- VPDPBSUD
   vector .pF3 0x0F3851 [vex [.avxVnniInt8] .w0, evexWhen .avx10Aux .w0 (.full 4)] do  -- VPDPBSUDS
   vector .pF3 0x0F3852 [evex [.avx512bf16] .w0 (.full 4)] do  -- VDPBF16PS
   vector .pF3 0x0F3872  -- VCVTNEPS2BF16
   vector .pF3 0x0F3874 [evexWhen .avx10Aux .w0 (.full 2)] do  -- VCVTPH2BF8
   vector .pF3 0x0F38B0 [vex [.avxNeConvert] .w0] do  -- VCVTNEEBF162PS
   vector .pF3 0x0F38B1 [vex [.avxNeConvert] .w0] do  -- VBCSTNEBF162PS
   vector .pF3 0x0F38D2 [vex [.avxVnniInt16] .w0, evexWhen .avx10Aux .w0 (.full 4)] do  -- VPDPWSUD
   vector .pF3 0x0F38D3 [vex [.avxVnniInt16] .w0, evexWhen .avx10Aux .w0 (.full 4)] do  -- VPDPWSUDS
   vector .pF3 0x0F38DA [vex [.sm4, .avx] .w0, evex [.sm4, .avx10] .w0 .fullMem] do  -- VSM4KEY4
   vector .pF3 0x0F38F5 [vexOrApx [.bmi2] .wig] do  -- PEXT
   vector .pF3 0x0F38F7 [vexOrApx [.bmi2] .wig] do  -- SARX
  [given [.only64] <| vectors .p66 0x0F38E0 16 [vexOrApx [.cmpccxadd] .wig] do  -- CMPccXADD
  [lenient .movbeTwoSizes <|  -- MOVBE
  [op 0x0F3880 [.mandatory .p66, .has .vmx, .memory] do  -- INVEPT
  [vector .np 0x0F3850 [vex [.avxVnniInt8] .w0, evexWhen .avx10Aux .w0 (.full 4)] do  -- VPDPBUUD
  [vector .np 0x0F38B0 [vex [.avxNeConvert] .w0] do  -- VCVTNEOPH2PS
  [vector .np 0x0F38D2 [vex [.avxVnniInt16] .w0, evexWhen .avx10Aux .w0 (.full 4)] do  -- VPDPWUUD
  [vector .p66 0x0F3800 [sinceSsse3, evexBw] do  -- PSHUFB
  [vector .p66 0x0F3810 [evex [.avx512bw] .w1 .fullMem] do  -- VPSRLVW
  [vector .p66 0x0F3820 [sinceSse41, evex [.avx512bw] .wig .halfMem] do  -- PMOVSXBW
  [vector .p66 0x0F3830 [sinceSse41, evex [.avx512bw] .wig .halfMem] do  -- PMOVZXBW
  [vector .p66 0x0F3840 [sinceSse41, evex32] do  -- PMULLD
  [vector .p66 0x0F3862 [evex [.avx512vbmi2] .w0 (.bytes 1)] do  -- VPEXPANDB
  [vector .p66 0x0F3870 [evex [.avx512vbmi2] .w1 .fullMem] do  -- VPSHLDVW
  [vector .p66 0x0F3890 [vex [.avx2] .w0] do  -- VPGATHERDD
  [vector .p66 0x0F38A0 [evex [] .w0 (.bytes 4)] do  -- VPSCATTERDD
  [vector .p66 0x0F38C4 [evex [.avx512cd] .w0 (.full 4)] do  -- VPCONFLICTD
  row0F380x ++ row0F381x ++ row0F382x ++ row0F383x ++ row0F384x ++ row0F385x ++ row0F386x ++
  row0F387x ++ row0F388x ++ row0F389x ++ row0F38Ax ++ row0F38Bx ++ row0F38Cx ++ row0F38Dx ++
  row0F38Ex ++ row0F38Fx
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
/-! Opcodes after 0F 38. SDM 2D Table A-4.
/-- Some Intel processors reject MOVBE with both 66 and REX.W. -/
@[expose] public section
def map0F38Lines : List Line :=
def row0F380x : List Line :=
def row0F381x : List Line :=
def row0F382x : List Line :=
def row0F383x : List Line :=
def row0F384x : List Line :=
def row0F385x : List Line :=
def row0F386x : List Line :=
def row0F387x : List Line :=
def row0F388x : List Line :=
def row0F389x : List Line :=
def row0F38Ax : List Line :=
def row0F38Bx : List Line :=
def row0F38Cx : List Line :=
def row0F38Dx : List Line :=
def row0F38Ex : List Line :=
def row0F38Fx : List Line :=
end X86.Decode
Modified from the data files of Intel XED, Copyright (c) 2016-2024 Intel Corporation (NOTICE). -/
module
namespace X86.Decode
open Insn DecodeM Field
public import X86.Decode.GeneralField
public import X86.Decode.Line
public import X86.Decode.SimdField
