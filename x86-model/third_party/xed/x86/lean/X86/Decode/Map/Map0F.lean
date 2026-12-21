





















       (.doubleShift .left (← opSize) (.inPlace (← rm)) (← regGpr) (.imm (← imm8)) .set),
       (.doubleShift .right (← opSize) (.inPlace (← rm)) (← regGpr) (.imm (← imm8)) .set),
       (.packed (.fromInt .signed .b32 .double) (← unary (floatSource ignoredEr))),
       (.packed (.fromInt .unsigned .b32 .double) (← unary (floatSource ignoredEr))),
       (.packed (.toInt .rounded .double .signed .b32) (← unary (floatSource er))),
       (.packed (.toInt .rounded .double .signed .b64) (← unary (floatSource er))),
       (.packed (.toInt .rounded .double .unsigned .b32) (← unary (floatSource er))),
       (.packed (.toInt .rounded .double .unsigned .b64) (← unary (floatSource er))),
       (.packed (.toInt .rounded .single .signed .b32) (← unary (floatSource er))),
       (.packed (.toInt .rounded .single .signed .b64) (← unary (floatSource er))),
       (.packed (.toInt .rounded .single .unsigned .b32) (← unary (floatSource er))),
       (.packed (.toInt .rounded .single .unsigned .b64) (← unary (floatSource er))),
       (.packed (.toInt .truncated .double .signed .b32) (← unary (floatSource sae))),
       (.packed (.toInt .truncated .double .signed .b64) (← unary (floatSource sae))),
       (.packed (.toInt .truncated .double .unsigned .b32) (← unary (floatSource sae))),
       (.packed (.toInt .truncated .double .unsigned .b64) (← unary (floatSource sae))),
       (.packed (.toInt .truncated .single .signed .b32) (← unary (floatSource sae))),
       (.packed (.toInt .truncated .single .signed .b64) (← unary (floatSource sae))),
       (.packed (.toInt .truncated .single .unsigned .b32) (← unary (floatSource sae))),
       (.packed (.toInt .truncated .single .unsigned .b64) (← unary (floatSource sae))),
       (.toGpr .rounded .double .signed (← opSize32or64) (← regGpr) (← scalarSource er)),
       (.toGpr .rounded .double .unsigned (← opSize32or64) (← regGpr) (← scalarSource er)),
       (.toGpr .rounded .single .signed (← opSize32or64) (← regGpr) (← scalarSource er)),
       (.toGpr .rounded .single .unsigned (← opSize32or64) (← regGpr) (← scalarSource er)),
       (.toGpr .truncated .double .signed (← opSize32or64) (← regGpr) (← scalarSource sae)),
       (.toGpr .truncated .double .unsigned (← opSize32or64) (← regGpr) (← scalarSource sae)),
       (.toGpr .truncated .single .signed (← opSize32or64) (← regGpr) (← scalarSource sae)),
       (.toGpr .truncated .single .unsigned (← opSize32or64) (← regGpr) (← scalarSource sae)),
       [evexScalar [] .size32 (.bytes 4), evexScalar [] .size64 (.bytes 8)] do
       [evexScalar [] .size32 (.bytes 4), evexScalar [] .size64 (.bytes 8)] do
       [needing .avx10v2 (evex128 [] .w0 (.bytes 4))] do
       [needing .avx10v2 (evex128 [] .w0 (.bytes 4))] do
       [sse [.sse2], vexAvx, evex [] .w1 .fullMem] do
       [sse [.sse2], vexAvx, evex [] .w1 .fullMem] do
       [sse [.sse2], vexAvx, evex [] .w1 .fullMem] do
       [sse [.sse2], vexAvx, evex [] .w1 .fullMem] do
       [sse [.sse2], vexAvx, evexScalar [] .size32 (.bytes 4), evexScalar [] .size64 (.bytes 8)] do
       [sse [.sse2], vexAvx128, evex128 [] .w1 (.bytes 8)] do
       [sse [.sse2], vexAvx128, evex128 [] .w1 (.bytes 8)] do
       [sse [.sse2], vexAvx128, evex128 [] .w1 (.bytes 8)] do
       [sse [.sse2], vexAvx128, evex128 [] .w1 (.bytes 8)] do
       [sse [.sse2], vexAvx128, evex128 [] .w1 (.bytes 8)] do
       [sse [.sse2], vexAvx128, evex128 [] .w1 (.bytes 8)] do
       [sse [.sse2], vexAvx128, evex128 [] .wig (.bytes 4)] do
       [sse [.sse2], vexAvx128, evex128 [] .wig (.bytes 4)] do
       [sse [.sse2], vexAvx128, evex128 [] .wig (.bytes 8)] do
       [sse [.sse2], vexAvx128, evex128 [] .wig (.bytes 8)] do
       [sse [.sse], vexAvx, evexScalar [] .size32 (.bytes 4), evexScalar [] .size64 (.bytes 8)] do
       op 0x0F01 [.intel, .mandatory .p66, .modrm 0xCC, .has .hypervisor]
     (pure (.cache .serialize)),
     (pure (.confidential (.snp .psmash))),
     (pure (.confidential (.snp .rmpadjust))),
     (pure (.confidential (.snp .rmpquery))),
     (pure (.confidential (.snp .rmpread))),
     (pure (.confidential (.snp .rmpupdate))),
     (pure (.confidential .pbndkb)),
     (pure (.confidential .pconfig)),
     (pure (.confidential .tdcall)),
     (pure (.privileged .erets)),
     (pure (.privileged .eretu)),
     (pure (.privileged .rdmsrlist)),
     (pure (.privileged .wrmsrlist)),
     (pure (.svm .skinit)),
     (pure (.uintr .testui)),
     (pure (.vmx .seamcall)),
     amdMayIgnore .lockedRmpupdate .lock
     amdMayIgnore .lockedVerw .lock
     checkComxLength
     checkComxLength
     checkComxLength
     checkComxLength
     let sz ← branchOpSize
     let v ← maskOperands (floatScalar sae)
     let v ← maskOperands (floatScalar sae)
     let v ← maskOperands (floatSource sae)
     let v ← maskOperands (floatSource sae)
     let v ← packed invalid
     let v ← packed invalid
     let v ← scalar invalid
     let v ← scalar invalid
     require (!(← head).prefix66)
     return .bitOps (.bitModify .btc (← opSize) (← rmwDest) (← bitIndex)),
     return .bitOps (.bitModify .btr (← opSize) (← rmwDest) (← bitIndex)),
     return .bitOps (.bitModify .bts (← opSize) (← rmwDest) (← bitIndex)),
     return .bitOps (.countZeros .high (← opSize) (← regGpr) (← rm) .set),
     return .bitOps (.countZeros .low (← opSize) (← regGpr) (← rm) .set),
     return .bitOps (.popcnt (← opSize) (← regGpr) (← rm) .set),
     return .branch (.jcc (← cond) sz (← signedFor sz.size))]
     return .cache (.cldemote (← mem)),
     return .cache (.clflush (← mem)),
     return .cache (.clflushopt (← mem)),
     return .cache (.clwb (← mem)),
     return .cache (.clzero (← dataSeg) (← addressSize)),
     return .cache (.prefetch .rst2 (← mem)),
     return .cet (.clrssbsy (← mem)),
     return .cet (.incssp (← opSize32or64) (← rmGpr)),
     return .cet (.rdssp (← opSize32or64) (← rmGpr)),
     return .cet (.rstorssp (← mem)),
     return .confidential (.pvalidate (← dataSeg) (← addressSize)),
     return .confidential (.snp .rmpupdate),
     return .exchange (.cmpxchg8b16b .b32 (← lock) (← mem)),
     return .exchange (.cmpxchg8b16b .b64 (← lock) (← mem)),
     return .mmxMove (.maskmovq (← dataSeg) (← addressSize) (← mmxReg) (← mmxRm)),
     return .mmxMove (.movFromInt (← opSize32or64) (← mmxReg) (← gprMem)),
     return .mmxMove (.movFromInt .b64 (← mmxReg) (← gprMem)),
     return .mmxMove (.movq (← mmxReg) (← mmxRm)),
     return .mmxMove (.movq (← mmxRm) (← mmxReg)),
     return .mmxMove (.movToInt (← opSize32or64) (← gprMem) (← mmxReg)),
     return .mmxMove (.movToInt .b64 (← gprMem) (← mmxReg)),
     return .mmxMove (.pextrw (← regGpr) (← mmxRm) (← imm8)),
     return .mmxMove (.pinsrw (← mmxReg) (← gprMem) (← imm8)),
     return .move (.cmovcc (← cond) (← opSize) (.inPlace (← regGpr)) (← rm)),
     return .move (.movnti (← opSize32or64) (← mem) (← regGpr)),
     return .opmask (.binary .kadd .b16 (← maskReg) (← vvvvMask) (← maskRm)),
     return .opmask (.binary .kadd .b32 (← maskReg) (← vvvvMask) (← maskRm)),
     return .opmask (.binary .kadd .b64 (← maskReg) (← vvvvMask) (← maskRm)),
     return .opmask (.binary .kadd .b8 (← maskReg) (← vvvvMask) (← maskRm)),
     return .opmask (.binary .kand .b16 (← maskReg) (← vvvvMask) (← maskRm)),
     return .opmask (.binary .kand .b32 (← maskReg) (← vvvvMask) (← maskRm)),
     return .opmask (.binary .kand .b64 (← maskReg) (← vvvvMask) (← maskRm)),
     return .opmask (.binary .kand .b8 (← maskReg) (← vvvvMask) (← maskRm)),
     return .opmask (.binary .kandn .b16 (← maskReg) (← vvvvMask) (← maskRm)),
     return .opmask (.binary .kandn .b32 (← maskReg) (← vvvvMask) (← maskRm)),
     return .opmask (.binary .kandn .b64 (← maskReg) (← vvvvMask) (← maskRm)),
     return .opmask (.binary .kandn .b8 (← maskReg) (← vvvvMask) (← maskRm)),
     return .opmask (.binary .kor .b16 (← maskReg) (← vvvvMask) (← maskRm)),
     return .opmask (.binary .kor .b32 (← maskReg) (← vvvvMask) (← maskRm)),
     return .opmask (.binary .kor .b64 (← maskReg) (← vvvvMask) (← maskRm)),
     return .opmask (.binary .kor .b8 (← maskReg) (← vvvvMask) (← maskRm)),
     return .opmask (.binary .kxnor .b16 (← maskReg) (← vvvvMask) (← maskRm)),
     return .opmask (.binary .kxnor .b32 (← maskReg) (← vvvvMask) (← maskRm)),
     return .opmask (.binary .kxnor .b64 (← maskReg) (← vvvvMask) (← maskRm)),
     return .opmask (.binary .kxnor .b8 (← maskReg) (← vvvvMask) (← maskRm)),
     return .opmask (.binary .kxor .b16 (← maskReg) (← vvvvMask) (← maskRm)),
     return .opmask (.binary .kxor .b32 (← maskReg) (← vvvvMask) (← maskRm)),
     return .opmask (.binary .kxor .b64 (← maskReg) (← vvvvMask) (← maskRm)),
     return .opmask (.binary .kxor .b8 (← maskReg) (← vvvvMask) (← maskRm)),
     return .opmask (.kmov .b16 (.toGpr (← regGpr) (← maskRm))),
     return .opmask (.kmov .b16 (.toMem (← mem) (← maskReg))),
     return .opmask (.kmov .b16 (← gprToMask)),
     return .opmask (.kmov .b16 (← intoMask)),
     return .opmask (.kmov .b32 (.toGpr (← regGpr) (← maskRm))),
     return .opmask (.kmov .b32 (.toMem (← mem) (← maskReg))),
     return .opmask (.kmov .b32 (← gprToMask)),
     return .opmask (.kmov .b32 (← intoMask)),
     return .opmask (.kmov .b64 (.toGpr (← regGpr) (← maskRm))),
     return .opmask (.kmov .b64 (.toMem (← mem) (← maskReg))),
     return .opmask (.kmov .b64 (← gprToMask)),
     return .opmask (.kmov .b64 (← intoMask)),
     return .opmask (.kmov .b8 (.toGpr (← regGpr) (← maskRm))),
     return .opmask (.kmov .b8 (.toMem (← mem) (← maskReg))),
     return .opmask (.kmov .b8 (← gprToMask)),
     return .opmask (.kmov .b8 (← intoMask)),
     return .opmask (.knot .b16 (← maskReg) (← maskRm)),
     return .opmask (.knot .b32 (← maskReg) (← maskRm)),
     return .opmask (.knot .b64 (← maskReg) (← maskRm)),
     return .opmask (.knot .b8 (← maskReg) (← maskRm)),
     return .opmask (.kortest .b16 (← maskReg) (← maskRm)),
     return .opmask (.kortest .b32 (← maskReg) (← maskRm)),
     return .opmask (.kortest .b64 (← maskReg) (← maskRm)),
     return .opmask (.kortest .b8 (← maskReg) (← maskRm)),
     return .opmask (.ktest .b16 (← maskReg) (← maskRm)),
     return .opmask (.ktest .b32 (← maskReg) (← maskRm))]
     return .opmask (.ktest .b64 (← maskReg) (← maskRm)),
     return .opmask (.ktest .b8 (← maskReg) (← maskRm)),
     return .opmask (.kunpck .b16 (← maskReg) (← vvvvMask) (← maskRm)),
     return .opmask (.kunpck .b32 (← maskReg) (← vvvvMask) (← maskRm)),
     return .opmask (.kunpck .b8 (← maskReg) (← vvvvMask) (← maskRm))]
     return .privileged (.invlpga (← addressSize)),
     return .privileged (.invlpgb (← addressSize)),
     return .privileged (.lkgs (← rm)),
     return .segment (.readBase (← opSize32or64) (← rmGpr) .fs),
     return .segment (.readBase (← opSize32or64) (← rmGpr) .gs),
     return .segment (.verw (← rm)),
     return .segment (.writeBase (← opSize32or64) .fs (← rmGpr)),
     return .segment (.writeBase (← opSize32or64) .gs (← rmGpr)),
     return .shift
     return .shift
     return .shift (.doubleShift .left (← opSize) (.inPlace (← rm)) (← regGpr) .cl .set),
     return .shift (.doubleShift .right (← opSize) (.inPlace (← rm)) (← regGpr) .cl .set),
     return .simdCompare (.pcmpeq .b16 (← orMmx (packed invalid))),
     return .simdCompare (.pcmpeq .b32 (← orMmx (packed invalid))),
     return .simdCompare (.pcmpeq .b8 (← orMmx (packed invalid))),
     return .simdCompare (.pcmpgt .b16 (← orMmx (packed invalid))),
     return .simdCompare (.pcmpgt .b32 (← orMmx (packed invalid))),
     return .simdCompare (.pcmpgt .b8 (← orMmx (packed invalid))),
     return .simdCompare (.vpcmp .equal .b16 (← maskOperands vecSource)),
     return .simdCompare (.vpcmp .equal .b32 (← maskOperands vecSource)),
     return .simdCompare (.vpcmp .equal .b8 (← maskOperands vecSource)),
     return .simdCompare (.vpcmp .greater .b16 (← maskOperands vecSource)),
     return .simdCompare (.vpcmp .greater .b32 (← maskOperands vecSource)),
     return .simdCompare (.vpcmp .greater .b8 (← maskOperands vecSource)),
     return .simdConvert
     return .simdConvert
     return .simdConvert
     return .simdConvert
     return .simdConvert
     return .simdConvert
     return .simdConvert
     return .simdConvert
     return .simdConvert
     return .simdConvert
     return .simdConvert
     return .simdConvert
     return .simdConvert
     return .simdConvert
     return .simdConvert
     return .simdConvert
     return .simdConvert
     return .simdConvert
     return .simdConvert
     return .simdConvert
     return .simdConvert
     return .simdConvert
     return .simdConvert
     return .simdConvert
     return .simdConvert
     return .simdConvert
     return .simdConvert (.fromMmx .double (← vecReg) (← mmxMem)),
     return .simdConvert (.fromMmx .single (← vecReg) (← mmxMem)),
     return .simdConvert (.packed (.float .double .single) (← unary (floatSource er))),
     return .simdConvert (.packed (.float .single .double) (← unary (floatSource sae))),
     return .simdConvert (.packed (.fromInt .signed .b32 .single) (← unary (floatSource er))),
     return .simdConvert (.packed (.fromInt .signed .b64 .double) (← unary (floatSource er))),
     return .simdConvert (.packed (.fromInt .signed .b64 .single) (← unary (floatSource er))),
     return .simdConvert (.packed (.fromInt .unsigned .b32 .single) (← unary (floatSource er))),
     return .simdConvert (.packed (.fromInt .unsigned .b64 .double) (← unary (floatSource er))),
     return .simdConvert (.packed (.fromInt .unsigned .b64 .single) (← unary (floatSource er))),
     return .simdConvert (.scalar .double .single (← scalar (floatScalar er))),
     return .simdConvert (.scalar .single .double (← scalar (floatScalar sae))),
     return .simdConvert (.toMmx .rounded .double (← mmxReg) (← vecMem)),
     return .simdConvert (.toMmx .rounded .single (← mmxReg) (← vecMem)),
     return .simdConvert (.toMmx .truncated .double (← mmxReg) (← vecMem)),
     return .simdConvert (.toMmx .truncated .single (← mmxReg) (← vecMem)),
     return .simdConvert (← convertFromGpr .signed .double),
     return .simdConvert (← convertFromGpr .signed .single),
     return .simdConvert (← convertFromGpr .unsigned .double),
     return .simdConvert (← convertFromGpr .unsigned .single),
     return .simdFloat (.addsub .double (← packed invalid)),
     return .simdFloat (.addsub .single (← packed invalid)),
     return .simdFloat (.cmpPacked (← floatPredicate) .double v),
     return .simdFloat (.cmpPacked (← floatPredicate) .single v),
     return .simdFloat (.cmpPackedToMask (← floatPredicate) .double v),
     return .simdFloat (.cmpPackedToMask (← floatPredicate) .single v),
     return .simdFloat (.cmpScalar (← floatPredicate) .double v),
     return .simdFloat (.cmpScalar (← floatPredicate) .single v),
     return .simdFloat (.cmpScalarToMask (← floatPredicate) .double v.mask v.dst v.left v.right),
     return .simdFloat (.cmpScalarToMask (← floatPredicate) .single v.mask v.dst v.left v.right),
     return .simdFloat (.comis .quiet .double (← vecReg) (← scalarSource sae)),
     return .simdFloat (.comis .quiet .single (← vecReg) (← scalarSource sae)),
     return .simdFloat (.comis .signaling .double (← vecReg) (← scalarSource sae)),
     return .simdFloat (.comis .signaling .single (← vecReg) (← scalarSource sae)),
     return .simdFloat (.horizontal .hadd .double (← packed invalid)),
     return .simdFloat (.horizontal .hadd .single (← packed invalid)),
     return .simdFloat (.horizontal .hsub .double (← packed invalid)),
     return .simdFloat (.horizontal .hsub .single (← packed invalid)),
     return .simdFloat (.packed .add .double (← packed (floatSource er))),
     return .simdFloat (.packed .add .single (← packed (floatSource er))),
     return .simdFloat (.packed .div .double (← packed (floatSource er))),
     return .simdFloat (.packed .div .single (← packed (floatSource er))),
     return .simdFloat (.packed .max .double (← packed (floatSource sae))),
     return .simdFloat (.packed .max .single (← packed (floatSource sae))),
     return .simdFloat (.packed .min .double (← packed (floatSource sae))),
     return .simdFloat (.packed .min .single (← packed (floatSource sae))),
     return .simdFloat (.packed .mul .double (← packed (floatSource er))),
     return .simdFloat (.packed .mul .single (← packed (floatSource er))),
     return .simdFloat (.packed .sub .double (← packed (floatSource er))),
     return .simdFloat (.packed .sub .single (← packed (floatSource er))),
     return .simdFloat (.scalar .add .double (← scalar (floatScalar er))),
     return .simdFloat (.scalar .add .single (← scalar (floatScalar er))),
     return .simdFloat (.scalar .div .double (← scalar (floatScalar er))),
     return .simdFloat (.scalar .div .single (← scalar (floatScalar er))),
     return .simdFloat (.scalar .max .double (← scalar (floatScalar sae)))]
     return .simdFloat (.scalar .max .single (← scalar (floatScalar sae))),
     return .simdFloat (.scalar .min .double (← scalar (floatScalar sae))),
     return .simdFloat (.scalar .min .single (← scalar (floatScalar sae))),
     return .simdFloat (.scalar .mul .double (← scalar (floatScalar er))),
     return .simdFloat (.scalar .mul .single (← scalar (floatScalar er))),
     return .simdFloat (.scalar .sub .double (← scalar (floatScalar er))),
     return .simdFloat (.scalar .sub .single (← scalar (floatScalar er))),
     return .simdFloat (.sqrtPacked .double (← unary (floatSource er))),
     return .simdFloat (.sqrtPacked .single (← unary (floatSource er))),
     return .simdFloat (.sqrtScalar .double (← scalar (floatScalar er))),
     return .simdFloat (.sqrtScalar .single (← scalar (floatScalar er))),
     return .simdFloat (.vcomx .quiet .double (← vecReg) (← floatScalar sae)),
     return .simdFloat (.vcomx .quiet .single (← vecReg) (← floatScalar sae)),
     return .simdFloat (.vcomx .signaling .double (← vecReg) (← floatScalar sae))]
     return .simdFloat (.vcomx .signaling .single (← vecReg) (← floatScalar sae)),
     return .simdInt (.binary (.padds .signed) .b16 (← orMmx (packed vecSource))),
     return .simdInt (.binary (.padds .signed) .b8 (← orMmx (packed vecSource))),
     return .simdInt (.binary (.padds .unsigned) .b16 (← orMmx (packed vecSource))),
     return .simdInt (.binary (.padds .unsigned) .b8 (← orMmx (packed vecSource))),
     return .simdInt (.binary (.pmax .signed) .b16 (← orMmx (packed vecSource))),
     return .simdInt (.binary (.pmax .unsigned) .b8 (← orMmx (packed vecSource))),
     return .simdInt (.binary (.pmin .signed) .b16 (← orMmx (packed vecSource))),
     return .simdInt (.binary (.pmin .unsigned) .b8 (← orMmx (packed vecSource))),
     return .simdInt (.binary (.pmuldq .unsigned) .b64 (← orMmx (packed vecSource))),
     return .simdInt (.binary (.pmulh .signed) .b16 (← orMmx (packed vecSource))),
     return .simdInt (.binary (.pmulh .unsigned) .b16 (← orMmx (packed vecSource))),
     return .simdInt (.binary (.psubs .signed) .b16 (← orMmx (packed vecSource))),
     return .simdInt (.binary (.psubs .signed) .b8 (← orMmx (packed vecSource))),
     return .simdInt (.binary (.psubs .unsigned) .b16 (← orMmx (packed vecSource))),
     return .simdInt (.binary (.psubs .unsigned) .b8 (← orMmx (packed vecSource))),
     return .simdInt (.binary .padd .b16 (← orMmx (packed vecSource))),
     return .simdInt (.binary .padd .b32 (← orMmx (packed vecSource)))]
     return .simdInt (.binary .padd .b64 (← orMmx (packed vecSource))),
     return .simdInt (.binary .padd .b8 (← orMmx (packed vecSource))),
     return .simdInt (.binary .pand .b32 (← orMmx (packed vecSource))),
     return .simdInt (.binary .pand .b64 (← orMmx (packed vecSource))),
     return .simdInt (.binary .pandn .b32 (← orMmx (packed vecSource))),
     return .simdInt (.binary .pandn .b64 (← orMmx (packed vecSource)))]
     return .simdInt (.binary .pavg .b16 (← orMmx (packed vecSource))),
     return .simdInt (.binary .pavg .b8 (← orMmx (packed vecSource))),
     return .simdInt (.binary .pmull .b16 (← orMmx (packed vecSource))),
     return .simdInt (.binary .por .b32 (← orMmx (packed vecSource))),
     return .simdInt (.binary .por .b64 (← orMmx (packed vecSource))),
     return .simdInt (.binary .psub .b16 (← orMmx (packed vecSource))),
     return .simdInt (.binary .psub .b32 (← orMmx (packed vecSource))),
     return .simdInt (.binary .psub .b64 (← orMmx (packed vecSource))),
     return .simdInt (.binary .psub .b8 (← orMmx (packed vecSource))),
     return .simdInt (.binary .pxor .b32 (← orMmx (packed vecSource))),
     return .simdInt (.binary .pxor .b64 (← orMmx (packed vecSource)))]
     return .simdInt (.floatLogic .and .double (← packed vecSource)),
     return .simdInt (.floatLogic .and .single (← packed vecSource)),
     return .simdInt (.floatLogic .andn .double (← packed vecSource)),
     return .simdInt (.floatLogic .andn .single (← packed vecSource)),
     return .simdInt (.floatLogic .or .double (← packed vecSource)),
     return .simdInt (.floatLogic .or .single (← packed vecSource)),
     return .simdInt (.floatLogic .xor .double (← packed vecSource)),
     return .simdInt (.floatLogic .xor .single (← packed vecSource)),
     return .simdInt (.pmadd .pmaddwd (← orMmx (packed vecMem))),
     return .simdInt (.psadbw (← orMmx unmasked)),
     return .simdInt (.shift .sar .b16 (← orMmx (packed vecMem))),
     return .simdInt (.shift .sar .b32 (← orMmx (packed vecMem))),
     return .simdInt (.shift .sar .b64 (← orMmx (packed vecMem))),
     return .simdInt (.shift .shl .b16 (← orMmx (packed vecMem))),
     return .simdInt (.shift .shl .b32 (← orMmx (packed vecMem))),
     return .simdInt (.shift .shl .b64 (← orMmx (packed vecMem))),
     return .simdInt (.shift .shr .b16 (← orMmx (packed vecMem))),
     return .simdInt (.shift .shr .b32 (← orMmx (packed vecMem))),
     return .simdInt (.shift .shr .b64 (← orMmx (packed vecMem))),
     return .simdInt (.shiftImm .rol .b32 (← shifted) (← imm8)),
     return .simdInt (.shiftImm .rol .b64 (← shifted) (← imm8)),
     return .simdInt (.shiftImm .ror .b32 (← shifted) (← imm8)),
     return .simdInt (.shiftImm .ror .b64 (← shifted) (← imm8)),
     return .simdInt (.shiftImm .sar .b16 (← shifted) (← imm8)),
     return .simdInt (.shiftImm .sar .b32 (← shifted) (← imm8)),
     return .simdInt (.shiftImm .sar .b64 (← shifted) (← imm8)),
     return .simdInt (.shiftImm .shl .b16 (← shifted) (← imm8)),
     return .simdInt (.shiftImm .shl .b32 (← shifted) (← imm8)),
     return .simdInt (.shiftImm .shl .b64 (← shifted) (← imm8)),
     return .simdInt (.shiftImm .shr .b16 (← shifted) (← imm8)),
     return .simdInt (.shiftImm .shr .b32 (← shifted) (← imm8)),
     return .simdInt (.shiftImm .shr .b64 (← shifted) (← imm8)),
     return .simdMath (.estimatePacked .rcp (← unary invalid)),
     return .simdMath (.estimatePacked .rsqrt (← unary invalid)),
     return .simdMath (.estimateScalar .rcp (← scalar invalid)),
     return .simdMath (.estimateScalar .rsqrt (← scalar invalid)),
     return .simdMove (.duplicateHalf .high (← unary vecMem)),
     return .simdMove (.duplicateHalf .low (← unary vecMem)),
     return .simdMove (.extrqImm (← vecRm) (← imm6) (← imm6)),
     return .simdMove (.insertq (← vecReg) (← vecRm)),
     return .simdMove (.insertqImm (← vecReg) (← vecRm) (← imm6) (← imm6)),
     return .simdMove (.lddqu (← form invalid) (← vecReg) (← mem)),
     return .simdMove (.maskmovdqu (← encoding) (← dataSeg) (← addressSize) (← vecReg) (← vecRm)),
     return .simdMove (.mov .aligned .b32 (← form masking) (← vecReg) (← vecMem)),
     return .simdMove (.mov .aligned .b32 (← form masking) (← vecRm) (.reg (← vecReg))),
     return .simdMove (.mov .aligned .b64 (← form masking) (← vecReg) (← vecMem)),
     return .simdMove (.mov .aligned .b64 (← form masking) (← vecRm) (.reg (← vecReg))),
     return .simdMove (.mov .aligned .double (← form masking) (← vecReg) (← vecMem)),
     return .simdMove (.mov .aligned .double (← form masking) (← vecRm) (.reg (← vecReg))),
     return .simdMove (.mov .aligned .single (← form masking) (← vecReg) (← vecMem)),
     return .simdMove (.mov .aligned .single (← form masking) (← vecRm) (.reg (← vecReg))),
     return .simdMove (.mov .unaligned .b16 (← form masking) (← vecReg) (← vecMem))]
     return .simdMove (.mov .unaligned .b16 (← form masking) (← vecRm) (.reg (← vecReg))),
     return .simdMove (.mov .unaligned .b32 (← form masking) (← vecReg) (← vecMem)),
     return .simdMove (.mov .unaligned .b32 (← form masking) (← vecRm) (.reg (← vecReg))),
     return .simdMove (.mov .unaligned .b64 (← form masking) (← vecReg) (← vecMem)),
     return .simdMove (.mov .unaligned .b64 (← form masking) (← vecRm) (.reg (← vecReg))),
     return .simdMove (.mov .unaligned .b8 (← form masking) (← vecReg) (← vecMem)),
     return .simdMove (.mov .unaligned .b8 (← form masking) (← vecRm) (.reg (← vecReg))),
     return .simdMove (.mov .unaligned .double (← form masking) (← vecReg) (← vecMem)),
     return .simdMove (.mov .unaligned .double (← form masking) (← vecRm) (.reg (← vecReg))),
     return .simdMove (.mov .unaligned .single (← form masking) (← vecReg) (← vecMem)),
     return .simdMove (.mov .unaligned .single (← form masking) (← vecRm) (.reg (← vecReg))),
     return .simdMove (.movddup (← unary vecMem)),
     return .simdMove (.movFromInt (← encoding) .b32 (← vecReg) (← gprMem)),
     return .simdMove (.movFromInt (← encoding) .b32 (← vecReg) (← gprMem)),
     return .simdMove (.movFromInt (← encoding) .b64 (← vecReg) (← gprMem)),
     return .simdMove (.movFromInt (← encoding) .b64 (← vecReg) (← gprMem)),
     return .simdMove (.movHalf .double .high (← mergeInto vecMem)),
     return .simdMove (.movHalf .double .low (← mergeInto vecMem)),
     return .simdMove (.movHalf .single .high (← mergeInto vecMem)),
     return .simdMove (.movHalf .single .low (← mergeInto vecMem)),
     return .simdMove (.movHalfStore .double .high (← encoding) (← mem) (← vecReg)),
     return .simdMove (.movHalfStore .double .low (← encoding) (← mem) (← vecReg)),
     return .simdMove (.movHalfStore .single .high (← encoding) (← mem) (← vecReg)),
     return .simdMove (.movHalfStore .single .low (← encoding) (← mem) (← vecReg)),
     return .simdMove (.movLowest (← encoding) .b32 (← vecReg) (← vecRm)),
     return .simdMove (.movLowest (← encoding) .b32 (← vecRm) (← vecReg)),
     return .simdMove (.movLowest (← encoding) .b64 (← vecReg) (← vecRm)),
     return .simdMove (.movLowest (← encoding) .b64 (← vecRm) (← vecReg)),
     return .simdMove (.movmsk .b32 (← form invalid) (← regGpr) (← vecRm)),
     return .simdMove (.movmsk .b64 (← form invalid) (← regGpr) (← vecRm)),
     return .simdMove (.movntdq (← form (pure ())) (← mem) (← vecReg)),
     return .simdMove (.movntp .double (← form (pure ())) (← mem) (← vecReg)),
     return .simdMove (.movntp .single (← form (pure ())) (← mem) (← vecReg)),
     return .simdMove (.movntScalar .b32 (← mem) (← vecReg)),
     return .simdMove (.movntScalar .b64 (← mem) (← vecReg)),
     return .simdMove (.movScalar .b32 (← merged masking vecReg vecRm)),
     return .simdMove (.movScalar .b32 (← merged masking vecRm vecReg)),
     return .simdMove (.movScalar .b64 (← merged masking vecReg vecRm)),
     return .simdMove (.movScalar .b64 (← merged masking vecRm vecReg)),
     return .simdMove (.movScalarLoad .b32 (← scalarForm masking) (← vecReg) (← mem)),
     return .simdMove (.movScalarLoad .b64 (← scalarForm masking) (← vecReg) (← mem)),
     return .simdMove (.movScalarStore .b32 (← scalarForm mergeMask) (← mem) (← vecReg)),
     return .simdMove (.movScalarStore .b64 (← scalarForm mergeMask) (← mem) (← vecReg)),
     return .simdMove (.movStore .aligned .b32 (← form mergeMask) (← mem) (← vecReg)),
     return .simdMove (.movStore .aligned .b64 (← form mergeMask) (← mem) (← vecReg)),
     return .simdMove (.movStore .aligned .double (← form mergeMask) (← mem) (← vecReg)),
     return .simdMove (.movStore .aligned .single (← form mergeMask) (← mem) (← vecReg)),
     return .simdMove (.movStore .unaligned .b16 (← form mergeMask) (← mem) (← vecReg))]
     return .simdMove (.movStore .unaligned .b32 (← form mergeMask) (← mem) (← vecReg)),
     return .simdMove (.movStore .unaligned .b64 (← form mergeMask) (← mem) (← vecReg)),
     return .simdMove (.movStore .unaligned .b8 (← form mergeMask) (← mem) (← vecReg)),
     return .simdMove (.movStore .unaligned .double (← form mergeMask) (← mem) (← vecReg)),
     return .simdMove (.movStore .unaligned .single (← form mergeMask) (← mem) (← vecReg)),
     return .simdMove (.movToInt (← encoding) .b32 (← gprMem) (← vecReg)),
     return .simdMove (.movToInt (← encoding) .b32 (← gprMem) (← vecReg)),
     return .simdMove (.movToInt (← encoding) .b64 (← gprMem) (← vecReg)),
     return .simdMove (.movToInt (← encoding) .b64 (← gprMem) (← vecReg)),
     return .simdMove (.pextr (← encoding) .b16 (.reg (← regGpr)) (← vecRm) (← imm8)),
     return .simdMove (.pinsr .b16 (← mergeInto gprMem) (← imm8)),
     return .simdMove (.pmovmskb (← form invalid) (← regGpr) (← vecRm)),
     return .simdShuffle (.pack .signed .dw (← orMmx (packed vecSource))),
     return .simdShuffle (.pack .signed .wb (← orMmx (packed vecSource))),
     return .simdShuffle (.pack .unsigned .wb (← orMmx (packed vecSource))),
     return .simdShuffle (.shiftBytes .left (← shiftedUnmasked) (← imm8)),
     return .simdShuffle (.shiftBytes .right (← shiftedUnmasked) (← imm8)),
     return .simdShuffle (.shuffle .pshufd (← orMmx (unary vecSource)) (← imm8)),
     return .simdShuffle (.shuffle .pshufhw (← orMmx (unary vecSource)) (← imm8)),
     return .simdShuffle (.shuffle .pshuflw (← orMmx (unary vecSource)) (← imm8)),
     return .simdShuffle (.shufp .b32 (← packed vecSource) (← imm8)),
     return .simdShuffle (.shufp .b64 (← packed vecSource) (← imm8)),
     return .simdShuffle (.unpck .high .b16 (← orMmx (packed vecSource))),
     return .simdShuffle (.unpck .high .b32 (← orMmx (packed vecSource))),
     return .simdShuffle (.unpck .high .b64 (← orMmx (packed vecSource))),
     return .simdShuffle (.unpck .high .b8 (← orMmx (packed vecSource))),
     return .simdShuffle (.unpck .high .double (.vec (← packed vecSource))),
     return .simdShuffle (.unpck .high .single (.vec (← packed vecSource))),
     return .simdShuffle (.unpck .low .b16 (← orMmx (packed vecSource))),
     return .simdShuffle (.unpck .low .b32 (← orMmx (packed vecSource))),
     return .simdShuffle (.unpck .low .b64 (← orMmx (packed vecSource))),
     return .simdShuffle (.unpck .low .b8 (← orMmx (packed vecSource))),
     return .simdShuffle (.unpck .low .double (.vec (← packed vecSource))),
     return .simdShuffle (.unpck .low .single (.vec (← packed vecSource))),
     return .state (.fxrstor (← opSize32or64) (← mem)),
     return .state (.fxsave (← opSize32or64) (← mem)),
     return .state (.ldmxcsr (← mem)),
     return .state (.stmxcsr (← mem)),
     return .state (.vldmxcsr (← mem)),
     return .state (.vstmxcsr (← mem)),
     return .state (.xrstor .xrstor (← opSize32or64) (← mem)),
     return .state (.xrstor .xrstors (← opSize32or64) (← mem)),
     return .state (.xsave .xsave (← opSize32or64) (← mem)),
     return .state (.xsave .xsavec (← opSize32or64) (← mem)),
     return .state (.xsave .xsaveopt (← opSize32or64) (← mem)),
     return .state (.xsave .xsaves (← opSize32or64) (← mem)),
     return .svm (.vmload (← addressSize)),
     return .svm (.vmrun (← addressSize)),
     return .svm (.vmsave (← addressSize)),
     return .system (.ptwrite (← opSize32or64) (← rm)),
     return .system (.random .rdrand (← opSize) (← rmGpr)),
     return .system (.random .rdseed (← opSize) (← rmGpr)),
     return .system (.rdpid (← rmGpr)),
     return .uintr (.senduipi (← rmGpr)),
     return .vmx (.vmclear (← mem)),
     return .vmx (.vmptrld (← mem)),
     return .vmx (.vmptrst (← mem)),
     return .vmx (.vmread (← modeSize) (← rm) (← regGpr)),
     return .vmx (.vmwrite (← modeSize) (← regGpr) (← rm)),
     return .vmx (.vmxon (← mem)),
     return .wait (.monitor (← dataSeg) (← addressSize)),
     return .wait (.monitorx (← dataSeg) (← addressSize)),
     return .wait (.tpause (← rmGpr)),
     return .wait (.umonitor (← dataSeg) (← addressSize) (← rmGpr)),
     return .wait (.umwait (← rmGpr)),
   -- A shift count in memory is 16 bytes at every vector length.
   -- AMD refuses the register form.
   -- What 0F 18 to 0F 1F mean when no line above claims them.
   -- Without their features TZCNT and LZCNT run as BSF and BSR.
   given [.digit 0] <| vector .p66 0x0F72 [evex32] do  -- VPRORD
   given [.digit 0] <| vector .p66 0x0F72 [evex64] do  -- VPRORQ
   given [.digit 0] <| vector .p66 0x0F78 [sse [.sse4a]] do  -- EXTRQ
   given [.digit 1] <| vector .p66 0x0F72 [evex32] do  -- VPROLD
   given [.digit 1] <| vector .p66 0x0F72 [evex64] do  -- VPROLQ
   given [.digit 2] <| vector .p66 0x0F71 [sinceMmx, evexBw] do  -- PSRLW
   given [.digit 2] <| vector .p66 0x0F72 [sinceMmx, evex32] do  -- PSRLD
   given [.digit 2] <| vector .p66 0x0F73 [sinceMmx, evex64] do  -- PSRLQ
   given [.digit 3] <| vector .p66 0x0F73 [sse [.sse2], vexInt .wig, evexBw] do  -- PSRLDQ
   given [.digit 4] <| vector .p66 0x0F71 [sinceMmx, evexBw] do  -- PSRAW
   given [.digit 4] <| vector .p66 0x0F72 [evex64] do  -- VPSRAQ
   given [.digit 4] <| vector .p66 0x0F72 [sinceMmx, evex32] do  -- PSRAD
   given [.digit 6] <| vector .p66 0x0F71 [sinceMmx, evexBw] do  -- PSLLW
   given [.digit 6] <| vector .p66 0x0F72 [sinceMmx, evex32] do  -- PSLLD
   given [.digit 6] <| vector .p66 0x0F73 [sinceMmx, evex64] do  -- PSLLQ
   given [.digit 7] <| vector .p66 0x0F73 [sse [.sse2], vexInt .wig, evexBw] do  -- PSLLDQ
   given [.memory, .digit 2] <| vector .np 0x0FAE [sse [.sse]] do  -- LDMXCSR
   given [.memory, .digit 2] <| vector .np 0x0FAE [vexAvx128] do  -- VLDMXCSR
   given [.memory, .digit 3] <| vector .np 0x0FAE [sse [.sse]] do  -- STMXCSR
   given [.memory, .digit 3] <| vector .np 0x0FAE [vexAvx128] do  -- VSTMXCSR
   given [.memory] <| vector .np 0x0F11 [sse [.sse], vexAvx, evex [] .w0 .fullMem] do  -- MOVUPS
   given [.memory] <| vector .np 0x0F29 [sse [.sse], vexAvx, evex [] .w0 .fullMem] do  -- MOVAPS
   given [.memory] <| vector .np 0x0F6F [mmx [.mmx]] do  -- MOVQ
   given [.memory] <| vector .np 0x0F7F [mmx [.mmx]] do  -- MOVQ
   given [.memory] <| vector .p66 0x0F11 [sse [.sse2], vexAvx, evex [] .w1 .fullMem] do  -- MOVUPD
   given [.memory] <| vector .p66 0x0F12  -- MOVLPD
   given [.memory] <| vector .p66 0x0F16  -- MOVHPD
   given [.memory] <| vector .p66 0x0F29 [sse [.sse2], vexAvx, evex [] .w1 .fullMem] do  -- MOVAPD
   given [.memory] <| vector .p66 0x0F7F  -- MOVDQA VMOVDQA64
   given [.memory] <| vector .p66 0x0F7F [evex [] .w0 .fullMem] do  -- VMOVDQA32
   given [.memory] <| vector .p66 0x0FD6  -- MOVQ
   given [.memory] <| vector .p66 0x0FD6 [needing .avx10v2 (evex128 [] .w0 (.bytes 4))] do  -- VMOVD
   given [.memory] <| vector .pF2 0x0F10 [sse [.sse2], vexAvx, evexScalar64] do  -- MOVSD
   given [.memory] <| vector .pF2 0x0F11 [sse [.sse2], vexAvx, evexScalar64] do  -- MOVSD
   given [.memory] <| vector .pF2 0x0F7F [evex [.avx512bw] .w0 .fullMem] do  -- VMOVDQU8
   given [.memory] <| vector .pF2 0x0F7F [evex [.avx512bw] .w1 .fullMem] do  -- VMOVDQU16
   given [.memory] <| vector .pF3 0x0F10 [sse [.sse], vexAvx, evexScalar32] do  -- MOVSS
   given [.memory] <| vector .pF3 0x0F11 [sse [.sse], vexAvx, evexScalar32] do  -- MOVSS
   given [.memory] <| vector .pF3 0x0F7E  -- MOVQ
   given [.memory] <| vector .pF3 0x0F7E [needing .avx10v2 (evex128 [] .w0 (.bytes 4))] do  -- VMOVD
   given [.memory] <| vector .pF3 0x0F7F  -- MOVDQU VMOVDQU64
   given [.memory] <| vector .pF3 0x0F7F [evex [] .w0 .fullMem] do  -- VMOVDQU32
   given [.register] <| vector .np 0x0F11 [sse [.sse], vexAvx, evex [] .w0 .fullMem] do  -- MOVUPS
   given [.register] <| vector .np 0x0F29 [sse [.sse], vexAvx, evex [] .w0 .fullMem] do  -- MOVAPS
   given [.register] <| vector .np 0x0F6F [mmx [.mmx]] do  -- MOVQ
   given [.register] <| vector .np 0x0F7F [mmx [.mmx]] do  -- MOVQ
   given [.register] <| vector .p66 0x0F11 [sse [.sse2], vexAvx, evex [] .w1 .fullMem] do  -- MOVUPD
   given [.register] <| vector .p66 0x0F29 [sse [.sse2], vexAvx, evex [] .w1 .fullMem] do  -- MOVAPD
   given [.register] <| vector .p66 0x0F7F  -- MOVDQA VMOVDQA64
   given [.register] <| vector .p66 0x0F7F [evex [] .w0 .fullMem] do  -- VMOVDQA32
   given [.register] <| vector .p66 0x0FD6  -- MOVQ
   given [.register] <| vector .p66 0x0FD6  -- VMOVD
   given [.register] <| vector .pF2 0x0F10 [sse [.sse2], vexAvx, evexScalar64] do  -- MOVSD
   given [.register] <| vector .pF2 0x0F11 [sse [.sse2], vexAvx, evexScalar64] do  -- MOVSD
   given [.register] <| vector .pF2 0x0F7F [evex [.avx512bw] .w0 .fullMem] do  -- VMOVDQU8
   given [.register] <| vector .pF2 0x0F7F [evex [.avx512bw] .w1 .fullMem] do  -- VMOVDQU16
   given [.register] <| vector .pF3 0x0F10 [sse [.sse], vexAvx, evexScalar32] do  -- MOVSS
   given [.register] <| vector .pF3 0x0F11 [sse [.sse], vexAvx, evexScalar32] do  -- MOVSS
   given [.register] <| vector .pF3 0x0F7E  -- MOVQ
   given [.register] <| vector .pF3 0x0F7E  -- VMOVD
   given [.register] <| vector .pF3 0x0F7F  -- MOVDQU VMOVDQU64
   given [.register] <| vector .pF3 0x0F7F [evex [] .w0 .fullMem] do  -- VMOVDQU32
   given [.w .size32] <| vector .p66 0x0F6E  -- MOVD
   given [.w .size32] <| vector .p66 0x0F7E  -- MOVD
   given [.w .size64] <| vector .p66 0x0F6E  -- MOVQ
   given [.w .size64] <| vector .p66 0x0F7E  -- MOVQ
   lenient .skinitWithSvmLock <| op 0x0F01 [.mandatory .np, .modrm 0xDE, .has .svmLock]  -- SKINIT
   lenient .tdcallInGuest <|  -- TDCALL
   op 0x0F00 [.digit 1] do return .system (.str (← regMem16)),  -- STR
   op 0x0F00 [.digit 2] do return .privileged (.lldt (← rm)),  -- LLDT
   op 0x0F00 [.digit 3] do return .privileged (.ltr (← rm)),  -- LTR
   op 0x0F00 [.digit 4] do return .segment (.verr (← rm)),  -- VERR
   op 0x0F00 [.digit 5] do return .segment (.verw (← rm)),  -- VERW
   op 0x0F00 [.locked, .memory, .digit 5] do  -- VERW
   op 0x0F00 [.only64, .mandatory .pF2, .digit 6, .has .lkgs] do  -- LKGS
   op 0x0F01 [.digit 4] do return .system (.smsw (← regMem16)),  -- SMSW
   op 0x0F01 [.digit 6] do return .privileged (.lmsw (← rm)),  -- LMSW
   op 0x0F01 [.mandatory .np, .modrm 0xC0, .has .vmx] (pure (.vmx .enclv)),  -- ENCLV
   op 0x0F01 [.mandatory .np, .modrm 0xC1, .has .vmx] (pure (.vmx .vmcall)),  -- VMCALL
   op 0x0F01 [.mandatory .np, .modrm 0xC2, .has .vmx] (pure (.vmx .vmlaunch)),  -- VMLAUNCH
   op 0x0F01 [.mandatory .np, .modrm 0xC3, .has .vmx] (pure (.vmx .vmresume)),  -- VMRESUME
   op 0x0F01 [.mandatory .np, .modrm 0xC4, .has .vmx] (pure (.vmx .vmxoff)),  -- VMXOFF
   op 0x0F01 [.mandatory .np, .modrm 0xC5, .has .pconfig]  -- PCONFIG
   op 0x0F01 [.mandatory .np, .modrm 0xC6, .has .wrmsrns] (pure (.privileged .wrmsrns)),  -- WRMSRNS
   op 0x0F01 [.mandatory .np, .modrm 0xC8, .has .monitor] do  -- MONITOR
   op 0x0F01 [.mandatory .np, .modrm 0xC9, .has .monitor] (pure (.wait .mwait)),  -- MWAIT
   op 0x0F01 [.mandatory .np, .modrm 0xC9, .has .mwait] (pure (.wait .mwait)),  -- MWAIT
   op 0x0F01 [.mandatory .np, .modrm 0xCA, .has .smap] (pure (.privileged .clac)),  -- CLAC
   op 0x0F01 [.mandatory .np, .modrm 0xCB, .has .smap] (pure (.privileged .stac)),  -- STAC
   op 0x0F01 [.mandatory .np, .modrm 0xCF, .has .sgx] (pure (.confidential .encls)),  -- ENCLS
   op 0x0F01 [.mandatory .np, .modrm 0xD0, .has .xsave] (pure (.state .xgetbv)),  -- XGETBV
   op 0x0F01 [.mandatory .np, .modrm 0xD1, .has .xsave] (pure (.state .xsetbv)),  -- XSETBV
   op 0x0F01 [.mandatory .np, .modrm 0xD4, .has .vmx] (pure (.vmx .vmfunc)),  -- VMFUNC
   op 0x0F01 [.mandatory .np, .modrm 0xD5, .has .rtm] (pure (.tsx .xend)),  -- XEND
   op 0x0F01 [.mandatory .np, .modrm 0xD6, .has .hle] (pure (.tsx .xtest)),  -- XTEST
   op 0x0F01 [.mandatory .np, .modrm 0xD6, .has .rtm] (pure (.tsx .xtest)),  -- XTEST
   op 0x0F01 [.mandatory .np, .modrm 0xD7, .has .sgx] (pure (.confidential .enclu)),  -- ENCLU
   op 0x0F01 [.mandatory .np, .modrm 0xD8, .has .svm] do  -- VMRUN
   op 0x0F01 [.mandatory .np, .modrm 0xD9, .has .svm] (pure (.svm .vmmcall)),  -- VMMCALL
   op 0x0F01 [.mandatory .np, .modrm 0xDA, .has .svm] do  -- VMLOAD
   op 0x0F01 [.mandatory .np, .modrm 0xDB, .has .svm] do  -- VMSAVE
   op 0x0F01 [.mandatory .np, .modrm 0xDC, .has .skinit] (pure (.svm .stgi)),  -- STGI
   op 0x0F01 [.mandatory .np, .modrm 0xDC, .has .svm] (pure (.svm .stgi)),  -- STGI
   op 0x0F01 [.mandatory .np, .modrm 0xDC, .has .svmLock] (pure (.svm .stgi)),  -- STGI
   op 0x0F01 [.mandatory .np, .modrm 0xDD, .has .svm] (pure (.svm .clgi)),  -- CLGI
   op 0x0F01 [.mandatory .np, .modrm 0xDE, .has .skinit] (pure (.svm .skinit)),  -- SKINIT
   op 0x0F01 [.mandatory .np, .modrm 0xDE, .has .svm] (pure (.svm .skinit)),  -- SKINIT
   op 0x0F01 [.mandatory .np, .modrm 0xDF, .has .svm] do  -- INVLPGA
   op 0x0F01 [.mandatory .np, .modrm 0xE8, .has .serialize]  -- SERIALIZE
   op 0x0F01 [.mandatory .np, .modrm 0xEE, .has .pku] (pure (.system .rdpkru)),  -- RDPKRU
   op 0x0F01 [.mandatory .np, .modrm 0xEF, .has .pku] (pure (.system .wrpkru)),  -- WRPKRU
   op 0x0F01 [.mandatory .np, .modrm 0xFA, .has .monitorx] do  -- MONITORX
   op 0x0F01 [.mandatory .np, .modrm 0xFB, .has .monitorx] (pure (.wait .mwaitx)),  -- MWAITX
   op 0x0F01 [.mandatory .np, .modrm 0xFE, .has .invlpgb] do  -- INVLPGB
   op 0x0F01 [.mandatory .np, .modrm 0xFF, .has .invlpgb] (pure (.privileged .tlbsync)),  -- TLBSYNC
   op 0x0F01 [.mandatory .p66, .modrm 0xCC, .has .vmx] (pure (.confidential .tdcall)),  -- TDCALL
   op 0x0F01 [.mandatory .pF2, .modrm 0xD9, .has .svm] (pure (.svm .vmmcall)),  -- VMMCALL
   op 0x0F01 [.mandatory .pF2, .modrm 0xE8, .has .tsxLdtrk] (pure (.tsx .xsusldtrk)),  -- XSUSLDTRK
   op 0x0F01 [.mandatory .pF2, .modrm 0xE9, .has .tsxLdtrk] (pure (.tsx .xresldtrk)),  -- XRESLDTRK
   op 0x0F01 [.mandatory .pF2, .modrm 0xFE, .has .snp]  -- RMPUPDATE
   op 0x0F01 [.mandatory .pF2, .modrm 0xFF, .has .snp] do  -- PVALIDATE
   op 0x0F01 [.mandatory .pF3, .memory, .digit 5, .has .cetSs] do  -- RSTORSSP
   op 0x0F01 [.mandatory .pF3, .modrm 0xD9, .has .svm] (pure (.svm .vmmcall)),  -- VMMCALL
   op 0x0F01 [.mandatory .pF3, .modrm 0xE8, .has .cetSs] (pure (.cet .setssbsy)),  -- SETSSBSY
   op 0x0F01 [.mandatory .pF3, .modrm 0xEA, .has .cetSs] (pure (.cet .saveprevssp)),  -- SAVEPREVSSP
   op 0x0F01 [.mandatory .pF3, .modrm 0xFA, .has .mcommit] (pure (.cache .mcommit)),  -- MCOMMIT
   op 0x0F01 [.memory, .digit 0] do return .system (.sgdt (← tableOpSize) (← mem)),  -- SGDT
   op 0x0F01 [.memory, .digit 1] do return .system (.sidt (← tableOpSize) (← mem)),  -- SIDT
   op 0x0F01 [.memory, .digit 2] do return .privileged (.lgdt (← tableOpSize) (← mem)),  -- LGDT
   op 0x0F01 [.memory, .digit 3] do return .privileged (.lidt (← tableOpSize) (← mem)),  -- LIDT
   op 0x0F01 [.memory, .digit 7] do return .privileged (.invlpg (← mem)),  -- INVLPG
   op 0x0F01 [.modrm 0xC1, .has .hypervisor] unmodelled,  -- VMCALL is left to the hypervisor.
   op 0x0F01 [.modrm 0xD4, .has .hypervisor] unmodelled,  -- VMFUNC is left to the hypervisor.
   op 0x0F01 [.modrm 0xD9, .has .hypervisor] unmodelled,  -- VMMCALL is left to the hypervisor.
   op 0x0F01 [.modrm 0xF9, .has .rdtscp] (pure (.system .rdtscp)),  -- RDTSCP
   op 0x0F01 [.noRep, .modrm 0xFC, .has .clzero] do  -- CLZERO
   op 0x0F01 [.noRep, .modrm 0xFD, .has .rdpru] (pure (.system .rdpru)),  -- RDPRU
   op 0x0F01 [.not64, .locked, .mandatory .pF2, .modrm 0xFE, .has .snp] do  -- RMPUPDATE
   op 0x0F01 [.only64, .mandatory .np, .modrm 0xC7, .has .pbndkb]  -- PBNDKB
   op 0x0F01 [.only64, .mandatory .p66, .modrm 0xCD, .has .vmx] (pure (.vmx .seamret)),  -- SEAMRET
   op 0x0F01 [.only64, .mandatory .p66, .modrm 0xCE, .has .vmx] (pure (.vmx .seamops)),  -- SEAMOPS
   op 0x0F01 [.only64, .mandatory .p66, .modrm 0xCF, .has .vmx]  -- SEAMCALL
   op 0x0F01 [.only64, .mandatory .pF2, .modrm 0xC6, .has .msrlist]  -- RDMSRLIST
   op 0x0F01 [.only64, .mandatory .pF2, .modrm 0xCA, .has .fred]  -- ERETS
   op 0x0F01 [.only64, .mandatory .pF2, .modrm 0xFD, .has .rmpread]  -- RMPREAD
   op 0x0F01 [.only64, .mandatory .pF3, .modrm 0xC6, .has .msrlist]  -- WRMSRLIST
   op 0x0F01 [.only64, .mandatory .pF3, .modrm 0xCA, .has .fred]  -- ERETU
   op 0x0F01 [.only64, .mandatory .pF3, .modrm 0xEC, .has .uintr] (pure (.uintr .uiret)),  -- UIRET
   op 0x0F01 [.only64, .mandatory .pF3, .modrm 0xED, .has .uintr]  -- TESTUI
   op 0x0F01 [.only64, .mandatory .pF3, .modrm 0xEE, .has .uintr] (pure (.uintr .clui)),  -- CLUI
   op 0x0F01 [.only64, .mandatory .pF3, .modrm 0xEF, .has .uintr] (pure (.uintr .stui)),  -- STUI
   op 0x0F01 [.only64, .mandatory .pF3, .modrm 0xFD, .has .rmpquery]  -- RMPQUERY
   op 0x0F01 [.only64, .mandatory .pF3, .modrm 0xFE, .has .snp]  -- RMPADJUST
   op 0x0F01 [.only64, .mandatory .pF3, .modrm 0xFF, .has .snp]  -- PSMASH
   op 0x0F01 [.only64, .modrm 0xF8] (pure (.privileged .swapgs)),  -- SWAPGS
   op 0x0F02 [] do return .segment (.lar (← opSize) (← regGpr) (← rm)),  -- LAR
   op 0x0F03 [] do return .segment (.lsl (← opSize) (← regGpr) (← rm)),  -- LSL
   op 0x0F05 [.amd] (pure (.far .syscall)),  -- SYSCALL
   op 0x0F05 [.only64] (pure (.far .syscall)),  -- SYSCALL
   op 0x0F06 [] (pure (.privileged .clts)),  -- CLTS
   op 0x0F07 [.amd, .not64] (pure (.privileged (.sysret .b32))),  -- SYSRET
   op 0x0F07 [.only64] do return .privileged (.sysret (← opSize32or64)),  -- SYSRET
   op 0x0F08 [] (pure (.privileged .invd)),  -- INVD
   op 0x0F09 [.mandatory .pF2, .has .wbnoinvd] (pure (.privileged .repneWbinvd)),  -- WBINVD
   op 0x0F09 [.mandatory .pF3, .has .wbnoinvd] (pure (.privileged .wbnoinvd)),  -- WBNOINVD
   op 0x0F09 [] (pure (.privileged .wbinvd)),  -- WBINVD
   op 0x0F0B [] (pure (.move .ud2)),  -- UD2
   op 0x0F0D [.amd, .register] (pure (.move .ud2)),
   op 0x0F0D [.memory, .digit 1] do return .cache (.prefetch .w (← mem)),  -- PREFETCHW
   op 0x0F0D [.memory, .digit 3] do return .cache (.prefetch .w (← mem)),  -- PREFETCHW
   op 0x0F0D [.memory] do return .cache (.prefetch .none (← mem)),  -- PREFETCH
   op 0x0F0D [.register] (ignoringOperand (.move .nop))]  -- NOP
   op 0x0F18 [.memory, .digit 0] do return .cache (.prefetch .nta (← mem)),  -- PREFETCHNTA
   op 0x0F18 [.memory, .digit 1] do return .cache (.prefetch .t0 (← mem)),  -- PREFETCHT0
   op 0x0F18 [.memory, .digit 2] do return .cache (.prefetch .t1 (← mem)),  -- PREFETCHT1
   op 0x0F18 [.memory, .digit 3] do return .cache (.prefetch .t2 (← mem)),  -- PREFETCHT2
   op 0x0F18 [.memory, .digit 4, .has .movrs] do  -- PREFETCHRST2
   op 0x0F18 [.memory, .digit 6] do return .cache (.prefetch .it1 (← mem)),  -- PREFETCHIT1
   op 0x0F18 [.memory, .digit 7] do return .cache (.prefetch .it0 (← mem)),  -- PREFETCHIT0
   op 0x0F1C [.mandatory .np, .memory, .digit 0, .has .cldemote] do  -- CLDEMOTE
   op 0x0F1E [.mandatory .pF3, .modrm 0xFA] (pure (.cet .endbr64)),  -- ENDBR64
   op 0x0F1E [.mandatory .pF3, .modrm 0xFB] (pure (.cet .endbr32)),  -- ENDBR32
   op 0x0F1E [.mandatory .pF3, .register, .digit 1] do  -- RDSSP
   op 0x0F21 [] do return .privileged (.movFromDr (← rmGpr) (← debugReg)),  -- MOV
   op 0x0F22 [] do return .privileged (.movToCr (← controlReg) (← rmGpr)),  -- MOV
   op 0x0F23 [] do return .privileged (.movToDr (← debugReg) (← rmGpr)),  -- MOV
   op 0x0F31 [] (pure (.system .rdtsc)),  -- RDTSC
   op 0x0F32 [] (pure (.privileged .rdmsr)),  -- RDMSR
   op 0x0F33 [] (pure (.system .rdpmc)),  -- RDPMC
   op 0x0F34 [.has .sep] (pure (.far .sysenter)),  -- SYSENTER
   op 0x0F35 [.has .sep] do return .privileged (.sysexit (← opSize32or64)),  -- SYSEXIT
   op 0x0F37 [.mandatory .np, .has .smx] (pure (.confidential .getsec))]  -- GETSEC
   op 0x0F78 [.mandatory .np, .has .vmx] do  -- VMREAD
   op 0x0F79 [.mandatory .np, .has .vmx] do  -- VMWRITE
   op 0x0FA1 [] do return .segment (.popSeg (← stackOpSize) .fs),  -- POP
   op 0x0FA2 [] (pure (.system .cpuid)),  -- CPUID
   op 0x0FA3 [] do return .bitOps (.bt (← opSize) (← rm) (← regSource)),  -- BT
   op 0x0FA4 [] do  -- SHLD
   op 0x0FA5 [] do  -- SHLD
   op 0x0FA8 [] do return .segment (.pushSeg (← stackOpSize) .gs),  -- PUSH
   op 0x0FA9 [] do return .segment (.popSeg (← stackOpSize) .gs),  -- POP
   op 0x0FAA [] (pure (.system .rsm)),  -- RSM
   op 0x0FAB [] do return .bitOps (.bitModify .bts (← opSize) (← rmwDest) (← regSource)),  -- BTS
   op 0x0FAC [] do  -- SHRD
   op 0x0FAD [] do  -- SHRD
   op 0x0FAE [.mandatory .np, .memory, .digit 0, .has .fxsave] do  -- FXSAVE
   op 0x0FAE [.mandatory .np, .memory, .digit 1, .has .fxsave] do  -- FXRSTOR
   op 0x0FAE [.mandatory .np, .memory, .digit 7, .has .clflush] do  -- CLFLUSH
   op 0x0FAE [.mandatory .np, .noRex2, .memory, .digit 4, .has .xsave] do  -- XSAVE
   op 0x0FAE [.mandatory .np, .noRex2, .memory, .digit 5, .has .xsave] do  -- XRSTOR
   op 0x0FAE [.mandatory .np, .noRex2, .memory, .digit 6, .has .xsaveopt] do  -- XSAVEOPT
   op 0x0FAE [.mandatory .np, .register, .digit 5, .has .sse2] (pure (.cache .lfence)),  -- LFENCE
   op 0x0FAE [.mandatory .np, .register, .digit 6, .has .sse2] (pure (.cache .mfence)),  -- MFENCE
   op 0x0FAE [.mandatory .np, .register, .digit 7, .has .mmxExt] (pure (.cache .sfence)),  -- SFENCE
   op 0x0FAE [.mandatory .np, .register, .digit 7, .has .sse] (pure (.cache .sfence)),  -- SFENCE
   op 0x0FAE [.mandatory .p66, .memory, .digit 6, .has .clwb] do  -- CLWB
   op 0x0FAE [.mandatory .p66, .memory, .digit 7, .has .clflushopt] do  -- CLFLUSHOPT
   op 0x0FAE [.mandatory .p66, .register, .digit 6, .has .waitpkg] do  -- TPAUSE
   op 0x0FAE [.mandatory .pF2, .register, .digit 6, .has .waitpkg] do  -- UMWAIT
   op 0x0FAE [.mandatory .pF3, .digit 4, .has .ptwrite] do  -- PTWRITE
   op 0x0FAE [.mandatory .pF3, .memory, .digit 6, .has .cetSs] do  -- CLRSSBSY
   op 0x0FAE [.mandatory .pF3, .register, .digit 5, .has .cetSs] do  -- INCSSP
   op 0x0FAE [.mandatory .pF3, .register, .digit 6, .has .waitpkg] do  -- UMONITOR
   op 0x0FAE [.only64, .mandatory .pF3, .register, .digit 0, .has .fsgsbase] do  -- RDFSBASE
   op 0x0FAE [.only64, .mandatory .pF3, .register, .digit 1, .has .fsgsbase] do  -- RDGSBASE
   op 0x0FAE [.only64, .mandatory .pF3, .register, .digit 2, .has .fsgsbase] do  -- WRFSBASE
   op 0x0FAE [.only64, .mandatory .pF3, .register, .digit 3, .has .fsgsbase] do  -- WRGSBASE
   op 0x0FAF [] do return .arithmetic (.imul (← opSize) (.inPlace (← regGpr)) (← rm) .set)]  -- IMUL
   op 0x0FB2 [] do return .segment (.loadFar (← opSize) .ss (← regGpr) (← mem)),  -- LSS
   op 0x0FB3 [] do return .bitOps (.bitModify .btr (← opSize) (← rmwDest) (← regSource)),  -- BTR
   op 0x0FB4 [] do return .segment (.loadFar (← opSize) .fs (← regGpr) (← mem)),  -- LFS
   op 0x0FB5 [] do return .segment (.loadFar (← opSize) .gs (← regGpr) (← mem)),  -- LGS
   op 0x0FB6 [] do return .move (.extend .unsigned (← opSize) (← regGpr) .b8 (← rm)),  -- MOVZX
   op 0x0FB7 [] do return .move (.extend .unsigned (← opSize) (← regGpr) .b16 (← rm)),  -- MOVZX
   op 0x0FB8 [.mandatory .pF3, .has .popcnt] do  -- POPCNT
   op 0x0FBA [.digit 4] do return .bitOps (.bt (← opSize) (← rm) (← bitIndex)),  -- BT
   op 0x0FBA [.digit 5] do  -- BTS
   op 0x0FBA [.digit 6] do  -- BTR
   op 0x0FBA [.digit 7] do  -- BTC
   op 0x0FBB [] do return .bitOps (.bitModify .btc (← opSize) (← rmwDest) (← regSource)),  -- BTC
   op 0x0FBC [.mandatory .pF3, .has .bmi1] do  -- TZCNT
   op 0x0FBC [] do return .bitOps (.scan .low (← opSize) (← regGpr) (← rm)),  -- BSF
   op 0x0FBD [.mandatory .pF3, .has .lzcnt] do  -- LZCNT
   op 0x0FBD [] do return .bitOps (.scan .high (← opSize) (← regGpr) (← rm)),  -- BSR
   op 0x0FBE [] do return .move (.extend .signed (← opSize) (← regGpr) .b8 (← rm)),  -- MOVSX
   op 0x0FBF [] do return .move (.extend .signed (← opSize) (← regGpr) .b16 (← rm))]  -- MOVSX
   op 0x0FC3 [.mandatory .np, .has .sse2] do  -- MOVNTI
   op 0x0FC7 [.mandatory .np, .memory, .digit 6, .has .vmx] do  -- VMPTRLD
   op 0x0FC7 [.mandatory .np, .memory, .digit 7, .has .vmx] do  -- VMPTRST
   op 0x0FC7 [.mandatory .np, .noRex2, .memory, .digit 3, .has .xsaves] do  -- XRSTORS
   op 0x0FC7 [.mandatory .np, .noRex2, .memory, .digit 4, .has .xsavec] do  -- XSAVEC
   op 0x0FC7 [.mandatory .np, .noRex2, .memory, .digit 5, .has .xsaves] do  -- XSAVES
   op 0x0FC7 [.mandatory .p66, .memory, .digit 6, .has .vmx] do  -- VMCLEAR
   op 0x0FC7 [.mandatory .pF3, .memory, .digit 6, .has .vmx] do  -- VMXON
   op 0x0FC7 [.mandatory .pF3, .register, .digit 7, .has .rdpid] do  -- RDPID
   op 0x0FC7 [.noRep, .register, .digit 6, .has .rdrand] do  -- RDRAND
   op 0x0FC7 [.noRep, .register, .digit 7, .has .rdseed] do  -- RDSEED
   op 0x0FC7 [.only64, .mandatory .pF3, .register, .digit 6, .has .uintr] do  -- SENDUIPI
   op 0x0FC7 [.w .size32, .digit 1] do  -- CMPXCHG8B
   op 0x0FC7 [.w .size64, .digit 1] do  -- CMPXCHG16B
   ops 0x0F18 8 [] (ignoringOperand (.move .nop))]  -- NOP
   ops 0x0FC8 8 [] do return .move (.bswap (← opSize) (← opcodeGpr))]  -- BSWAP
   vector .np 0x0F12 [sse [.sse], vexAvx128, evex128 [] .w0 (.bytes 8)] do  -- MOVLPS MOVHLPS
   vector .np 0x0F13 [sse [.sse], vexAvx128, evex128 [] .w0 (.bytes 8)] do  -- MOVLPS
   vector .np 0x0F14 [sse [.sse], vexAvx, evex32] do  -- UNPCKLPS
   vector .np 0x0F15 [sse [.sse], vexAvx, evex32] do  -- UNPCKHPS
   vector .np 0x0F16 [sse [.sse], vexAvx128, evex128 [] .w0 (.bytes 8)] do  -- MOVHPS MOVLHPS
   vector .np 0x0F17 [sse [.sse], vexAvx128, evex128 [] .w0 (.bytes 8)] do  -- MOVHPS
   vector .np 0x0F28 [sse [.sse], vexAvx, evex [] .w0 .fullMem] do  -- MOVAPS
   vector .np 0x0F2A [sse [.sse]] do  -- CVTPI2PS
   vector .np 0x0F2B [sse [.sse], vexAvx, evex [] .w0 .fullMem] do  -- MOVNTPS
   vector .np 0x0F2C [sse [.sse]] do  -- CVTTPS2PI
   vector .np 0x0F2D [sse [.sse]] do  -- CVTPS2PI
   vector .np 0x0F2E [sse [.sse], vexAvx, evexScalar32] do  -- UCOMISS
   vector .np 0x0F2F [sse [.sse], vexAvx, evexScalar32] do  -- COMISS
   vector .np 0x0F41 [vex256 [.avx512bw] .w1] do  -- KANDQ
   vector .np 0x0F41 [vex256 [.avx512f] .w0] do  -- KANDW
   vector .np 0x0F42 [vex256 [.avx512bw] .w1] do  -- KANDNQ
   vector .np 0x0F42 [vex256 [.avx512f] .w0] do  -- KANDNW
   vector .np 0x0F44 [vex128 [.avx512bw] .w1] do  -- KNOTQ
   vector .np 0x0F44 [vex128 [.avx512f] .w0] do  -- KNOTW
   vector .np 0x0F45 [vex256 [.avx512bw] .w1] do  -- KORQ
   vector .np 0x0F45 [vex256 [.avx512f] .w0] do  -- KORW
   vector .np 0x0F46 [vex256 [.avx512bw] .w1] do  -- KXNORQ
   vector .np 0x0F46 [vex256 [.avx512f] .w0] do  -- KXNORW
   vector .np 0x0F47 [vex256 [.avx512bw] .w1] do  -- KXORQ
   vector .np 0x0F47 [vex256 [.avx512f] .w0] do  -- KXORW
   vector .np 0x0F4A [vex256 [.avx512bw] .w1] do  -- KADDQ
   vector .np 0x0F4A [vex256 [.avx512dq] .w0] do  -- KADDW
   vector .np 0x0F4B [vex256 [.avx512bw] .w0] do  -- KUNPCKWD
   vector .np 0x0F4B [vex256 [.avx512bw] .w1] do  -- KUNPCKDQ
   vector .np 0x0F51 [sse [.sse], vexAvx, evex32] do  -- SQRTPS
   vector .np 0x0F52 [sse [.sse], vexAvx] do  -- RSQRTPS
   vector .np 0x0F53 [sse [.sse], vexAvx] do  -- RCPPS
   vector .np 0x0F54 [sse [.sse], vexAvx, evex [.avx512dq] .w0 (.full 4)] do  -- ANDPS
   vector .np 0x0F55 [sse [.sse], vexAvx, evex [.avx512dq] .w0 (.full 4)] do  -- ANDNPS
   vector .np 0x0F56 [sse [.sse], vexAvx, evex [.avx512dq] .w0 (.full 4)] do  -- ORPS
   vector .np 0x0F57 [sse [.sse], vexAvx, evex [.avx512dq] .w0 (.full 4)] do  -- XORPS
   vector .np 0x0F58 [sse [.sse], vexAvx, evex32] do  -- ADDPS
   vector .np 0x0F59 [sse [.sse], vexAvx, evex32] do  -- MULPS
   vector .np 0x0F5A [sse [.sse2], vexAvx, evex [] .w0 (.half 4)] do  -- CVTPS2PD
   vector .np 0x0F5B [evex [.avx512dq] .w1 (.full 8)] do  -- VCVTQQ2PS
   vector .np 0x0F5B [sse [.sse2], vexAvx, evex32] do  -- CVTDQ2PS
   vector .np 0x0F5C [sse [.sse], vexAvx, evex32] do  -- SUBPS
   vector .np 0x0F5D [sse [.sse], vexAvx, evex32] do  -- MINPS
   vector .np 0x0F5E [sse [.sse], vexAvx, evex32] do  -- DIVPS
   vector .np 0x0F5F [sse [.sse], vexAvx, evex32] do  -- MAXPS
   vector .np 0x0F6E [mmx [.mmx]] do  -- MOVD MOVQ
   vector .np 0x0F77 [mmx [.mmx]] (pure (.state .emms)),  -- EMMS
   vector .np 0x0F77 [vex256 [.avx] .wig] (pure (.state .vzeroall)),  -- VZEROALL
   vector .np 0x0F77 [vexAvx128] do return .state (← zeroUpper),  -- VZEROUPPER
   vector .np 0x0F78 [evex32] do  -- VCVTTPS2UDQ
   vector .np 0x0F78 [evex64] do  -- VCVTTPD2UDQ
   vector .np 0x0F79 [evex32] do  -- VCVTPS2UDQ
   vector .np 0x0F79 [evex64] do  -- VCVTPD2UDQ
   vector .np 0x0F7E [mmx [.mmx]] do  -- MOVD MOVQ
   vector .np 0x0F90 [vexOrApx [.avx512bw] .w1] do  -- KMOVQ
   vector .np 0x0F90 [vexOrApx [.avx512f] .w0] do  -- KMOVW
   vector .np 0x0F91 [vexOrApx [.avx512bw] .w1] do  -- KMOVQ
   vector .np 0x0F91 [vexOrApx [.avx512f] .w0] do  -- KMOVW
   vector .np 0x0F92 [vexOrApx [.avx512f] .w0] do  -- KMOVW
   vector .np 0x0F93 [vexOrApx [.avx512f] .w0] do  -- KMOVW
   vector .np 0x0F98 [vex128 [.avx512bw] .w1] do  -- KORTESTQ
   vector .np 0x0F98 [vex128 [.avx512f] .w0] do  -- KORTESTW
   vector .np 0x0F99 [vex128 [.avx512bw] .w1] do  -- KTESTQ
   vector .np 0x0F99 [vex128 [.avx512dq] .w0] do  -- KTESTW
   vector .np 0x0FC2 [evex32] do  -- VCMPPS
   vector .np 0x0FC2 [sse [.sse], vexAvx] do  -- CMPPS
   vector .np 0x0FC4 [mmxOfSse] do  -- PINSRW
   vector .np 0x0FC5 [mmxOfSse] do  -- PEXTRW
   vector .np 0x0FC6 [sse [.sse], vexAvx, evex32] do  -- SHUFPS
   vector .np 0x0FD7 [mmxOfSse] do return .mmxMove (.pmovmskb (← regGpr) (← mmxRm)),  -- PMOVMSKB
   vector .np 0x0FE7 [mmxOfSse] do return .mmxMove (.movntq (← mem) (← mmxReg)),  -- MOVNTQ
   vector .np 0x0FF7 [mmxOfSse] do  -- MASKMOVQ
   vector .p66 0x0F10 [sse [.sse2], vexAvx, evex [] .w1 .fullMem] do  -- MOVUPD
   vector .p66 0x0F13 [sse [.sse2], vexAvx128, evex128 [] .w1 (.bytes 8)] do  -- MOVLPD
   vector .p66 0x0F14 [sse [.sse2], vexAvx, evex64] do  -- UNPCKLPD
   vector .p66 0x0F15 [sse [.sse2], vexAvx, evex64] do  -- UNPCKHPD
   vector .p66 0x0F17 [sse [.sse2], vexAvx128, evex128 [] .w1 (.bytes 8)] do  -- MOVHPD
   vector .p66 0x0F28 [sse [.sse2], vexAvx, evex [] .w1 .fullMem] do  -- MOVAPD
   vector .p66 0x0F2A [sse [.sse2]] do  -- CVTPI2PD
   vector .p66 0x0F2B [sse [.sse2], vexAvx, evex [] .w1 .fullMem] do  -- MOVNTPD
   vector .p66 0x0F2C [sse [.sse2]] do  -- CVTTPD2PI
   vector .p66 0x0F2D [sse [.sse2]] do  -- CVTPD2PI
   vector .p66 0x0F2E [sse [.sse2], vexAvx, evexScalar64] do  -- UCOMISD
   vector .p66 0x0F2F [sse [.sse2], vexAvx, evexScalar64] do  -- COMISD
   vector .p66 0x0F41 [vex256 [.avx512bw] .w1] do  -- KANDD
   vector .p66 0x0F41 [vex256 [.avx512dq] .w0] do  -- KANDB
   vector .p66 0x0F42 [vex256 [.avx512bw] .w1] do  -- KANDND
   vector .p66 0x0F42 [vex256 [.avx512dq] .w0] do  -- KANDNB
   vector .p66 0x0F44 [vex128 [.avx512bw] .w1] do  -- KNOTD
   vector .p66 0x0F44 [vex128 [.avx512dq] .w0] do  -- KNOTB
   vector .p66 0x0F45 [vex256 [.avx512bw] .w1] do  -- KORD
   vector .p66 0x0F45 [vex256 [.avx512dq] .w0] do  -- KORB
   vector .p66 0x0F46 [vex256 [.avx512bw] .w1] do  -- KXNORD
   vector .p66 0x0F46 [vex256 [.avx512dq] .w0] do  -- KXNORB
   vector .p66 0x0F47 [vex256 [.avx512bw] .w1] do  -- KXORD
   vector .p66 0x0F47 [vex256 [.avx512dq] .w0] do  -- KXORB
   vector .p66 0x0F4A [vex256 [.avx512bw] .w1] do  -- KADDD
   vector .p66 0x0F4A [vex256 [.avx512dq] .w0] do  -- KADDB
   vector .p66 0x0F4B [vex256 [.avx512f] .w0] do  -- KUNPCKBW
   vector .p66 0x0F50 [sse [.sse2], vexAvx] do  -- MOVMSKPD
   vector .p66 0x0F51 [sse [.sse2], vexAvx, evex64] do  -- SQRTPD
   vector .p66 0x0F54 [sse [.sse2], vexAvx, evex [.avx512dq] .w1 (.full 8)] do  -- ANDPD
   vector .p66 0x0F55 [sse [.sse2], vexAvx, evex [.avx512dq] .w1 (.full 8)] do  -- ANDNPD
   vector .p66 0x0F56 [sse [.sse2], vexAvx, evex [.avx512dq] .w1 (.full 8)] do  -- ORPD
   vector .p66 0x0F57 [sse [.sse2], vexAvx, evex [.avx512dq] .w1 (.full 8)] do  -- XORPD
   vector .p66 0x0F58 [sse [.sse2], vexAvx, evex64] do  -- ADDPD
   vector .p66 0x0F59 [sse [.sse2], vexAvx, evex64] do  -- MULPD
   vector .p66 0x0F5A [sse [.sse2], vexAvx, evex64] do  -- CVTPD2PS
   vector .p66 0x0F5B [sse [.sse2], vexAvx, evex32] do  -- CVTPS2DQ
   vector .p66 0x0F5C [sse [.sse2], vexAvx, evex64] do  -- SUBPD
   vector .p66 0x0F5D [sse [.sse2], vexAvx, evex64] do  -- MINPD
   vector .p66 0x0F5E [sse [.sse2], vexAvx, evex64] do  -- DIVPD
   vector .p66 0x0F5F [sse [.sse2], vexAvx, evex64] do  -- MAXPD
   vector .p66 0x0F61 [sinceMmx, evexBw] do  -- PUNPCKLWD
   vector .p66 0x0F62 [sinceMmx, evex32] do  -- PUNPCKLDQ
   vector .p66 0x0F63 [sinceMmx, evexBw] do  -- PACKSSWB
   vector .p66 0x0F64 [evexBw] do  -- VPCMPGTB
   vector .p66 0x0F64 [sinceMmx] do  -- PCMPGTB
   vector .p66 0x0F65 [evexBw] do  -- VPCMPGTW
   vector .p66 0x0F65 [sinceMmx] do  -- PCMPGTW
   vector .p66 0x0F66 [evex32] do  -- VPCMPGTD
   vector .p66 0x0F66 [sinceMmx] do  -- PCMPGTD
   vector .p66 0x0F67 [sinceMmx, evexBw] do  -- PACKUSWB
   vector .p66 0x0F68 [sinceMmx, evexBw] do  -- PUNPCKHBW
   vector .p66 0x0F69 [sinceMmx, evexBw] do  -- PUNPCKHWD
   vector .p66 0x0F6A [sinceMmx, evex32] do  -- PUNPCKHDQ
   vector .p66 0x0F6B [sinceMmx, evex [.avx512bw] .w0 (.full 4)] do  -- PACKSSDW
   vector .p66 0x0F6C [sse [.sse2], vexInt .wig, evex64] do  -- PUNPCKLQDQ
   vector .p66 0x0F6D [sse [.sse2], vexInt .wig, evex64] do  -- PUNPCKHQDQ
   vector .p66 0x0F6F [evex [] .w0 .fullMem] do  -- VMOVDQA32
   vector .p66 0x0F6F [sse [.sse2], vexAvx, evex [] .w1 .fullMem] do  -- MOVDQA VMOVDQA64
   vector .p66 0x0F74 [evexBw] do  -- VPCMPEQB
   vector .p66 0x0F74 [sinceMmx] do  -- PCMPEQB
   vector .p66 0x0F75 [evexBw] do  -- VPCMPEQW
   vector .p66 0x0F75 [sinceMmx] do  -- PCMPEQW
   vector .p66 0x0F76 [evex32] do  -- VPCMPEQD
   vector .p66 0x0F76 [sinceMmx] do  -- PCMPEQD
   vector .p66 0x0F78 [evex [.avx512dq] .w0 (.half 4)] do  -- VCVTTPS2UQQ
   vector .p66 0x0F78 [evex [.avx512dq] .w1 (.full 8)] do  -- VCVTTPD2UQQ
   vector .p66 0x0F79 [evex [.avx512dq] .w0 (.half 4)] do  -- VCVTPS2UQQ
   vector .p66 0x0F79 [evex [.avx512dq] .w1 (.full 8)] do  -- VCVTPD2UQQ
   vector .p66 0x0F79 [sse [.sse4a]] do return .simdMove (.extrq (← vecReg) (← vecRm)),  -- EXTRQ
   vector .p66 0x0F7A [evex [.avx512dq] .w0 (.half 4)] do  -- VCVTTPS2QQ
   vector .p66 0x0F7A [evex [.avx512dq] .w1 (.full 8)] do  -- VCVTTPD2QQ
   vector .p66 0x0F7B [evex [.avx512dq] .w0 (.half 4)] do  -- VCVTPS2QQ
   vector .p66 0x0F7B [evex [.avx512dq] .w1 (.full 8)] do  -- VCVTPD2QQ
   vector .p66 0x0F7C [sse [.sse3], vexAvx] do  -- HADDPD
   vector .p66 0x0F7D [sse [.sse3], vexAvx] do  -- HSUBPD
   vector .p66 0x0F90 [vexOrApx [.avx512bw] .w1] do  -- KMOVD
   vector .p66 0x0F90 [vexOrApx [.avx512dq] .w0] do  -- KMOVB
   vector .p66 0x0F91 [vexOrApx [.avx512bw] .w1] do  -- KMOVD
   vector .p66 0x0F91 [vexOrApx [.avx512dq] .w0] do  -- KMOVB
   vector .p66 0x0F92 [vexOrApx [.avx512dq] .w0] do  -- KMOVB
   vector .p66 0x0F93 [vexOrApx [.avx512dq] .w0] do  -- KMOVB
   vector .p66 0x0F98 [vex128 [.avx512bw] .w1] do  -- KORTESTD
   vector .p66 0x0F98 [vex128 [.avx512dq] .w0] do  -- KORTESTB
   vector .p66 0x0F99 [vex128 [.avx512bw] .w1] do  -- KTESTD
   vector .p66 0x0F99 [vex128 [.avx512dq] .w0] do  -- KTESTB
   vector .p66 0x0FC2 [evex64] do  -- VCMPPD
   vector .p66 0x0FC2 [sse [.sse2], vexAvx] do  -- CMPPD
   vector .p66 0x0FC4 [sse [.sse2], vexAvx128, evex128 [.avx512bw] .wig (.bytes 2)] do  -- PINSRW
   vector .p66 0x0FC5 [sse [.sse2], vexAvx128, evex128 [.avx512bw] .wig (.bytes 2)] do  -- PEXTRW
   vector .p66 0x0FC6 [sse [.sse2], vexAvx, evex64] do  -- SHUFPD
   vector .p66 0x0FD1 [sinceMmx, evex [.avx512bw] .wig (.bytes 16)] do  -- PSRLW
   vector .p66 0x0FD2 [sinceMmx, evex [] .w0 (.bytes 16)] do  -- PSRLD
   vector .p66 0x0FD3 [sinceMmx, evex [] .w1 (.bytes 16)] do  -- PSRLQ
   vector .p66 0x0FD4 [sinceSse2, evex64] do  -- PADDQ
   vector .p66 0x0FD5 [sinceMmx, evexBw] do  -- PMULLW
   vector .p66 0x0FD7 [sse [.sse2], vexInt .wig] do  -- PMOVMSKB
   vector .p66 0x0FD8 [sinceMmx, evexBw] do  -- PSUBUSB
   vector .p66 0x0FD9 [sinceMmx, evexBw] do  -- PSUBUSW
   vector .p66 0x0FDA [sinceSse1, evexBw] do  -- PMINUB
   vector .p66 0x0FDB [evex32] do  -- VPANDD
   vector .p66 0x0FDB [sinceMmx, evex64] do  -- PAND VPANDQ
   vector .p66 0x0FDC [sinceMmx, evexBw] do  -- PADDUSB
   vector .p66 0x0FDD [sinceMmx, evexBw] do  -- PADDUSW
   vector .p66 0x0FDE [sinceSse1, evexBw] do  -- PMAXUB
   vector .p66 0x0FDF [evex32] do  -- VPANDND
   vector .p66 0x0FDF [sinceMmx, evex64] do  -- PANDN VPANDNQ
   vector .p66 0x0FE1 [sinceMmx, evex [.avx512bw] .wig (.bytes 16)] do  -- PSRAW
   vector .p66 0x0FE2 [evex [] .w1 (.bytes 16)] do  -- VPSRAQ
   vector .p66 0x0FE2 [sinceMmx, evex [] .w0 (.bytes 16)] do  -- PSRAD
   vector .p66 0x0FE3 [sinceSse1, evexBw] do  -- PAVGW
   vector .p66 0x0FE4 [sinceSse1, evexBw] do  -- PMULHUW
   vector .p66 0x0FE5 [sinceMmx, evexBw] do  -- PMULHW
   vector .p66 0x0FE6 [sse [.sse2], vexAvx, evex64] do  -- CVTTPD2DQ
   vector .p66 0x0FE7 [sse [.sse2], vexAvx, evex [] .w0 .fullMem] do  -- MOVNTDQ
   vector .p66 0x0FE8 [sinceMmx, evexBw] do  -- PSUBSB
   vector .p66 0x0FE9 [sinceMmx, evexBw] do  -- PSUBSW
   vector .p66 0x0FEA [sinceSse1, evexBw] do  -- PMINSW
   vector .p66 0x0FEB [evex32] do  -- VPORD
   vector .p66 0x0FEB [sinceMmx, evex64] do  -- POR VPORQ
   vector .p66 0x0FEC [sinceMmx, evexBw] do  -- PADDSB
   vector .p66 0x0FED [sinceMmx, evexBw] do  -- PADDSW
   vector .p66 0x0FEE [sinceSse1, evexBw] do  -- PMAXSW
   vector .p66 0x0FEF [evex32] do  -- VPXORD
   vector .p66 0x0FEF [sinceMmx, evex64] do  -- PXOR VPXORQ
   vector .p66 0x0FF1 [sinceMmx, evex [.avx512bw] .wig (.bytes 16)] do  -- PSLLW
   vector .p66 0x0FF2 [sinceMmx, evex [] .w0 (.bytes 16)] do  -- PSLLD
   vector .p66 0x0FF3 [sinceMmx, evex [] .w1 (.bytes 16)] do  -- PSLLQ
   vector .p66 0x0FF4 [sinceSse2, evex64] do  -- PMULUDQ
   vector .p66 0x0FF5 [sinceMmx, evexBw] do  -- PMADDWD
   vector .p66 0x0FF6 [sinceSse1, evexBw] do  -- PSADBW
   vector .p66 0x0FF7 [sse [.sse2], vexAvx128] do  -- MASKMOVDQU
   vector .p66 0x0FF8 [sinceMmx, evexBw] do  -- PSUBB
   vector .p66 0x0FF9 [sinceMmx, evexBw] do  -- PSUBW
   vector .p66 0x0FFA [sinceMmx, evex32] do  -- PSUBD
   vector .p66 0x0FFB [sinceSse2, evex64] do  -- PSUBQ
   vector .p66 0x0FFC [sinceMmx, evexBw] do  -- PADDB
   vector .p66 0x0FFD [sinceMmx, evexBw] do  -- PADDW
   vector .p66 0x0FFE [sinceMmx, evex32] do  -- PADDD
   vector .pF2 0x0F12 [sse [.sse3], vexAvx, evex [] .w1 .movddup] do  -- MOVDDUP
   vector .pF2 0x0F2A  -- CVTSI2SD
   vector .pF2 0x0F2B [sse [.sse4a]] do  -- MOVNTSD
   vector .pF2 0x0F2C [sse [.sse2], vexAvx, evexScalar [] .wig (.bytes 8)] do  -- CVTTSD2SI
   vector .pF2 0x0F2D [sse [.sse2], vexAvx, evexScalar [] .wig (.bytes 8)] do  -- CVTSD2SI
   vector .pF2 0x0F2E [evexWhen .avx10v2 .w1 (.bytes 8)] do  -- VUCOMXSD
   vector .pF2 0x0F2F [evexWhen .avx10v2 .w1 (.bytes 8)] do  -- VCOMXSD
   vector .pF2 0x0F51 [sse [.sse2], vexAvx, evexScalar64] do  -- SQRTSD
   vector .pF2 0x0F58 [sse [.sse2], vexAvx, evexScalar64] do  -- ADDSD
   vector .pF2 0x0F59 [sse [.sse2], vexAvx, evexScalar64] do  -- MULSD
   vector .pF2 0x0F5A [sse [.sse2], vexAvx, evexScalar64] do  -- CVTSD2SS
   vector .pF2 0x0F5C [sse [.sse2], vexAvx, evexScalar64] do  -- SUBSD
   vector .pF2 0x0F5D [sse [.sse2], vexAvx, evexScalar64] do  -- MINSD
   vector .pF2 0x0F5E [sse [.sse2], vexAvx, evexScalar64] do  -- DIVSD
   vector .pF2 0x0F5F [sse [.sse2], vexAvx, evexScalar64] do  -- MAXSD
   vector .pF2 0x0F6F [evex [.avx512bw] .w0 .fullMem] do  -- VMOVDQU8
   vector .pF2 0x0F6F [evex [.avx512bw] .w1 .fullMem] do  -- VMOVDQU16
   vector .pF2 0x0F70 [sinceSse1, evexBw] do  -- PSHUFW PSHUFLW
   vector .pF2 0x0F78 [evexScalar [] .wig (.bytes 8)] do  -- VCVTTSD2USI
   vector .pF2 0x0F78 [sse [.sse4a]] do  -- INSERTQ
   vector .pF2 0x0F79 [evexScalar [] .wig (.bytes 8)] do  -- VCVTSD2USI
   vector .pF2 0x0F79 [sse [.sse4a]] do  -- INSERTQ
   vector .pF2 0x0F7A [evex [.avx512dq] .w1 (.full 8)] do  -- VCVTUQQ2PS
   vector .pF2 0x0F7A [evex32] do  -- VCVTUDQ2PS
   vector .pF2 0x0F7B  -- VCVTUSI2SD
   vector .pF2 0x0F7C [sse [.sse3], vexAvx] do  -- HADDPS
   vector .pF2 0x0F7D [sse [.sse3], vexAvx] do  -- HSUBPS
   vector .pF2 0x0F92 [vexOrApx [.avx512bw] .size32] do  -- KMOVD
   vector .pF2 0x0F92 [vexOrApx [.avx512bw] .size64] do  -- KMOVQ
   vector .pF2 0x0F93 [vexOrApx [.avx512bw] .size32] do  -- KMOVD
   vector .pF2 0x0F93 [vexOrApx [.avx512bw] .size64] do  -- KMOVQ
   vector .pF2 0x0FC2 [evexScalar64] do  -- VCMPSD
   vector .pF2 0x0FC2 [sse [.sse2], vexAvx] do  -- CMPSD
   vector .pF2 0x0FD0 [sse [.sse3], vexAvx] do  -- ADDSUBPS
   vector .pF2 0x0FD6 [sse [.sse2]] do return .mmxMove (.movdq2q (← mmxReg) (← vecRm)),  -- MOVDQ2Q
   vector .pF2 0x0FE6 [sse [.sse2], vexAvx, evex64] do  -- CVTPD2DQ
   vector .pF3 0x0F12 [sse [.sse3], vexAvx, evex [] .w0 .fullMem] do  -- MOVSLDUP
   vector .pF3 0x0F16 [sse [.sse3], vexAvx, evex [] .w0 .fullMem] do  -- MOVSHDUP
   vector .pF3 0x0F2A  -- CVTSI2SS
   vector .pF3 0x0F2B [sse [.sse4a]] do  -- MOVNTSS
   vector .pF3 0x0F2C [sse [.sse], vexAvx, evexScalar [] .wig (.bytes 4)] do  -- CVTTSS2SI
   vector .pF3 0x0F2D [sse [.sse], vexAvx, evexScalar [] .wig (.bytes 4)] do  -- CVTSS2SI
   vector .pF3 0x0F2E [evexWhen .avx10v2 .w0 (.bytes 4)] do  -- VUCOMXSS
   vector .pF3 0x0F2F [evexWhen .avx10v2 .w0 (.bytes 4)] do  -- VCOMXSS
   vector .pF3 0x0F51 [sse [.sse], vexAvx, evexScalar32] do  -- SQRTSS
   vector .pF3 0x0F52 [sse [.sse], vexAvx] do  -- RSQRTSS
   vector .pF3 0x0F53 [sse [.sse], vexAvx] do  -- RCPSS
   vector .pF3 0x0F58 [sse [.sse], vexAvx, evexScalar32] do  -- ADDSS
   vector .pF3 0x0F59 [sse [.sse], vexAvx, evexScalar32] do  -- MULSS
   vector .pF3 0x0F5A [sse [.sse2], vexAvx, evexScalar32] do  -- CVTSS2SD
   vector .pF3 0x0F5B [sse [.sse2], vexAvx, evex32] do  -- CVTTPS2DQ
   vector .pF3 0x0F5C [sse [.sse], vexAvx, evexScalar32] do  -- SUBSS
   vector .pF3 0x0F5D [sse [.sse], vexAvx, evexScalar32] do  -- MINSS
   vector .pF3 0x0F5E [sse [.sse], vexAvx, evexScalar32] do  -- DIVSS
   vector .pF3 0x0F5F [sse [.sse], vexAvx, evexScalar32] do  -- MAXSS
   vector .pF3 0x0F6F [evex [] .w0 .fullMem] do  -- VMOVDQU32
   vector .pF3 0x0F6F [sse [.sse2], vexAvx, evex [] .w1 .fullMem] do  -- MOVDQU VMOVDQU64
   vector .pF3 0x0F70 [sse [.sse2], vexInt .wig, evexBw] do  -- PSHUFHW
   vector .pF3 0x0F78 [evexScalar [] .wig (.bytes 4)] do  -- VCVTTSS2USI
   vector .pF3 0x0F79 [evexScalar [] .wig (.bytes 4)] do  -- VCVTSS2USI
   vector .pF3 0x0F7A [evex [.avx512dq] .w1 (.full 8)] do  -- VCVTUQQ2PD
   vector .pF3 0x0F7A [evex [] .w0 (.half 4)] do  -- VCVTUDQ2PD
   vector .pF3 0x0F7B  -- VCVTUSI2SS
   vector .pF3 0x0FC2 [evexScalar32] do  -- VCMPSS
   vector .pF3 0x0FC2 [sse [.sse], vexAvx] do  -- CMPSS
   vector .pF3 0x0FD6 [sse [.sse2]] do return .mmxMove (.movq2dq (← vecReg) (← mmxRm)),  -- MOVQ2DQ
   vector .pF3 0x0FE6 [evex [.avx512dq] .w1 (.full 8)] do  -- VCVTQQ2PD
   vector .pF3 0x0FE6 [sse [.sse2], vexAvx, evex [] .w0 (.half 4)] do  -- CVTDQ2PD
  [op 0x0F00 [.digit 0] do return .system (.sldt (← regMem16)),  -- SLDT
  [op 0x0F20 [] do return .privileged (.movFromCr (← rmGpr) (← controlReg)),  -- MOV
  [op 0x0F30 [] (pure (.privileged .wrmsr)),  -- WRMSR
  [op 0x0FA0 [] do return .segment (.pushSeg (← stackOpSize) .fs),  -- PUSH
  [ops 0x0F40 16 [.has .cmov] do  -- CMOVcc
  [ops 0x0F80 16 [] do  -- Jcc
  [ops 0x0F90 16 [] do return .bitOps (.setcc (← cond) (← rm)),  -- SETcc
  [ops 0x0FB0 2 [] do return .exchange (.cmpxchg (← opSizeOrByte) (← rmwDest) (← reg)),  -- CMPXCHG
  [ops 0x0FC0 2 [] do return .exchange (.xadd (← opSizeOrByte) (← rmwDest) (← reg)),  -- XADD
  [vector .np 0x0F10 [sse [.sse], vexAvx, evex [] .w0 .fullMem] do  -- MOVUPS
  [vector .np 0x0F50 [sse [.sse], vexAvx] do  -- MOVMSKPS
  [vector .p66 0x0F60 [sinceMmx, evexBw] do  -- PUNPCKLBW
  [vector .p66 0x0F70 [sse [.sse2], vexInt .wig, evex32] do  -- PSHUFD
  [vector .p66 0x0FD0 [sse [.sse3], vexAvx] do  -- ADDSUBPD
  [vector .p66 0x0FE0 [sinceSse1, evexBw] do  -- PAVGB
  [vector .pF2 0x0FF0 [sse [.sse3], vexAvx] do  -- LDDQU
  row0F0x ++ row0F1x ++ row0F2x ++ row0F3x ++ row0F4x ++ row0F5x ++ row0F6x ++ row0F7x ++
  row0F8x ++ row0F9x ++ row0FAx ++ row0FBx ++ row0FCx ++ row0FDx ++ row0FEx ++ row0FFx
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
/-! Opcodes after 0F. SDM 2D Table A-3.
@[expose] public section
def map0FLines : List Line :=
def row0F0x : List Line :=
def row0F1x : List Line :=
def row0F2x : List Line :=
def row0F3x : List Line :=
def row0F4x : List Line :=
def row0F5x : List Line :=
def row0F6x : List Line :=
def row0F7x : List Line :=
def row0F8x : List Line :=
def row0F9x : List Line :=
def row0FAx : List Line :=
def row0FBx : List Line :=
def row0FCx : List Line :=
def row0FDx : List Line :=
def row0FEx : List Line :=
def row0FFx : List Line :=
end X86.Decode
Modified from the data files of Intel XED, Copyright (c) 2016-2024 Intel Corporation (NOTICE). -/
module
namespace X86.Decode
open Insn DecodeM Field
public import X86.Decode.GeneralField
public import X86.Decode.Line
public import X86.Decode.SimdField
public import X86.Decode.SystemField
