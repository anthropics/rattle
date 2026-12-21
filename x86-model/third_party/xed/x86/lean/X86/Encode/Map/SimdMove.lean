



























      [encoding e, dataSeg s, addressSize asz, vecReg src, vecRm mask]
      [encoding e, regGpr dst, vecRm src, imm8 index] ++
    fromInt parts lane ++ lowestLoad .memory parts lane
    let parts := [encoding e, gprMem dst, vecReg src]
    let parts := [encoding e, vecReg dst, gprMem src]
    lowestLoad .register [encoding e, vecReg dst, vecRm src] lane ++
    lowestStore .register [encoding e, vecRm dst, vecReg src] lane
    pextr [encoding e, gprMem (.reg dst), vecReg src, imm8 index] .b16
    scalarMove 0x10 .memory [scalarForm masking f, vecReg dst, mem src] lane
    scalarMove 0x10 .register [merged masking vecReg vecRm x] lane ++
    scalarMove 0x11 .memory [scalarForm mergeMask f, mem dst, vecReg src] lane
    scalarMove 0x11 .register [merged masking vecRm vecReg x] lane
    toInt parts lane ++ lowestStore .memory parts lane
    vecLoad [form masking f, vecReg dst, vecMem (.reg src)] a lane ++
    vecStore .register [form masking f, vecRm dst, vecReg src] a lane
    vector .np 0x0F12 (only128 .sse [] .w0 8) [mergeInto vecMem x]
    vector .np 0x0F13 (only128 .sse [] .w0 8) [encoding e, mem dst, vecReg src]
    vector .np 0x0F16 (only128 .sse [] .w0 8) [mergeInto vecMem x]
    vector .np 0x0F17 (only128 .sse [] .w0 8) [encoding e, mem dst, vecReg src]
    vector .np 0x0F2B (wholeVector .sse .w0) [form nothing f, mem dst, vecReg src]
    vector .np 0x0F50 [sse [.sse], vexAvx] [form invalid f, regGpr dst, vecRm src]
    vector .p66 0x0F13 (only128 .sse2 [] .w1 8) [encoding e, mem dst, vecReg src]
    vector .p66 0x0F17 (only128 .sse2 [] .w1 8) [encoding e, mem dst, vecReg src]
    vector .p66 0x0F2B (wholeVector .sse2 .w1) [form nothing f, mem dst, vecReg src]
    vector .p66 0x0F382A [sinceSse41, evex [] .w0 .fullMem] [form nothing f, vecReg dst, mem src]
    vector .p66 0x0F3830 [sinceSse41, evex [.avx512bw] .wig .halfMem] x
    vector .p66 0x0F3A17 (only128 .sse41 [] .wig 4) [encoding e, gprMem dst, vecReg src, imm8 index]
    vector .p66 0x0F3A18 [vex256 [.avx] .w0, evex256Up [.avx512dq] .w1 (.bytes 16)] x
    vector .p66 0x0F3A19 [vex256 [.avx] .w0, evex256Up [.avx512dq] .w1 (.bytes 16)] x
    vector .p66 0x0F3A21 (only128 .sse41 [] .w0 4) [mergeInto vecMem x, imm8 (src ++ dst ++ zeroed)]
    vector .p66 0x0F3A38 [vex256 [.avx2] .w0, evex256Up [.avx512dq] .w1 (.bytes 16)] x
    vector .p66 0x0F3A39 [vex256 [.avx2] .w0, evex256Up [.avx512dq] .w1 (.bytes 16)] x
    vector .p66 0x0F50 [sse [.sse2], vexAvx] [form invalid f, regGpr dst, vecRm src]
    vector .p66 0x0FC5 (only128 .sse2 [.avx512bw] .wig 2)  -- PEXTRW
    vector .p66 0x0FD7 [sse [.sse2], vexInt .wig] [form invalid f, regGpr dst, vecRm src]
    vector .p66 0x0FE7 (wholeVector .sse2 .w0) [form nothing f, mem dst, vecReg src]
    vector .p66 0x0FF7 [sse [.sse2], vexAvx128]
    vector .pF2 0x0F78 [sse [.sse4a]] [vecReg dst, vecRm src, imm6 width, imm6 index]
    vector .pF2 0x0FF0 [sse [.sse3], vexAvx] [form invalid f, vecReg dst, mem src]
    vector .pF3 0x0F12 (wholeVector .sse3 .w0) [unary vecMem x]
    vector .pF3 0x0F16 (wholeVector .sse3 .w0) [unary vecMem x]
    vectorIf [.digit 0] .p66 0x0F78 [sse [.sse4a]] [vecRm dst, imm6 width, imm6 index]
    vectorIf [.memory] .p66 0x0F12 (only128 .sse2 [] .w1 8) [mergeInto vecMem x]
    vectorIf [.memory] .p66 0x0F16 (only128 .sse2 [] .w1 8) [mergeInto vecMem x]
    vgather [length l, vecReg dst, vsib src, neededMask k] lane index
    vgatherVex [vexLength l, vecReg dst, vsib src, vvvvVec mask] lane index
    vmaskmovLoad [vexLength l, vecReg dst, vvvvVec mask, mem src] lane
    vmaskmovStore [vexLength l, mem dst, vvvvVec mask, vecReg src] lane
    vscatter [length l, vsib dst, vecReg src, neededMask k] lane index
  [Decode.needing .avx10v2 (evex128 [] .w0 (.bytes bytes))]
  [sse [legacy], vexAvx, evex [] w .fullMem]
  [sse [legacy], vexAvx128, evex128 wide w (.bytes bytes)]
  | .aligned, .b32 => vector .p66 0x0F6F [evex [] .w0 .fullMem] x  -- VMOVDQA32
  | .aligned, .b32 => vectorIf [c] .p66 0x0F7F [evex [] .w0 .fullMem] x  -- VMOVDQA32
  | .aligned, .b64 => vector .p66 0x0F6F (wholeVector .sse2 .w1) x  -- MOVDQA VMOVDQA64
  | .aligned, .b64 => vectorIf [c] .p66 0x0F7F (wholeVector .sse2 .w1) x  -- MOVDQA VMOVDQA64
  | .aligned, .double => vector .p66 0x0F28 (wholeVector .sse2 .w1) x  -- MOVAPD
  | .aligned, .double => vectorIf [c] .p66 0x0F29 (wholeVector .sse2 .w1) x  -- MOVAPD
  | .aligned, .single => vector .np 0x0F28 (wholeVector .sse .w0) x  -- MOVAPS
  | .aligned, .single => vectorIf [c] .np 0x0F29 (wholeVector .sse .w0) x  -- MOVAPS
  | .b16 => vector .p66 0x056E [evex128 [.avx512fp16] .wig (.bytes 2)] x  -- VMOVW
  | .b16 => vector .p66 0x057E [evex128 [.avx512fp16] .wig (.bytes 2)] x  -- VMOVW
  | .b16 => vector .p66 0x0F3A15 (only128 .sse41 [.avx512bw] .wig 2) x  -- PEXTRW
  | .b16 => vector .p66 0x0FC4 (only128 .sse2 [.avx512bw] .wig 2) x  -- PINSRW
  | .b16 => vectorIf [.only64] .pF2 0x056F [evex [.avx10, .movrs] .w1 .fullMem] x  -- VMOVRSW
  | .b16 => vectorIf [c] .pF3 (0x0500 + code) [evexScalar16] x  -- VMOVSH
  | .b16 => vectorIf [c] .pF3 0x056E (since10v2 2) x  -- VMOVW
  | .b16 => vectorIf [c] .pF3 0x057E (since10v2 2) x  -- VMOVW
  | .b32 => vector .p66 0x0F388C [vex [.avx2] .w0] x  -- VPMASKMOVD
  | .b32 => vector .p66 0x0F388E [vex [.avx2] .w0] x  -- VPMASKMOVD
  | .b32 => vectorIf [.only64] .pF3 0x056F [evex [.avx10, .movrs] .w0 .fullMem] x  -- VMOVRSD
  | .b32 => vectorIf [.w .size32] .p66 0x0F3A16 (only128 .sse41 [.avx512dq] .wig 4) x  -- PEXTRD
  | .b32 => vectorIf [.w .size32] .p66 0x0F3A22 (only128 .sse41 [.avx512dq] .wig 4) x  -- PINSRD
  | .b32 => vectorIf [.w .size32] .p66 0x0F6E (only128 .sse2 [] .wig 4) x  -- MOVD
  | .b32 => vectorIf [.w .size32] .p66 0x0F7E (only128 .sse2 [] .wig 4) x  -- MOVD
  | .b32 => vectorIf [c] .p66 0x0FD6 (since10v2 4) x  -- VMOVD
  | .b32 => vectorIf [c] .pF3 (0x0F00 + code) [sse [.sse], vexAvx, evexScalar32] x  -- MOVSS
  | .b32 => vectorIf [c] .pF3 0x0F7E (since10v2 4) x  -- VMOVD
  | .b32, .b32 => vector .p66 0x0F3890 [evex [] .w0 (.bytes 4)] x  -- VPGATHERDD
  | .b32, .b32 => vector .p66 0x0F3890 [vex [.avx2] .w0] x  -- VPGATHERDD
  | .b32, .b32 => vector .p66 0x0F38A0 [evex [] .w0 (.bytes 4)] x  -- VPSCATTERDD
  | .b32, .b64 => vector .p66 0x0F3891 [evex [] .w0 (.bytes 4)] x  -- VPGATHERQD
  | .b32, .b64 => vector .p66 0x0F3891 [vex [.avx2] .w0] x  -- VPGATHERQD
  | .b32, .b64 => vector .p66 0x0F38A1 [evex [] .w0 (.bytes 4)] x  -- VPSCATTERQD
  | .b32, .v128 => vector .p66 0x0F3A38 [evex256Up [] .w0 (.bytes 16)] x  -- VINSERTI32X4
  | .b32, .v128 => vector .p66 0x0F3A39 [evex256Up [] .w0 (.bytes 16)] x  -- VEXTRACTI32X4
  | .b32, .v256 => vector .p66 0x0F3A3A [evex512 [.avx512dq] .w0 (.bytes 32)] x  -- VINSERTI32X8
  | .b32, .v256 => vector .p66 0x0F3A3B [evex512 [.avx512dq] .w0 (.bytes 32)] x  -- VEXTRACTI32X8
  | .b64 => vector .p66 0x0F388C [vex [.avx2] .w1] x  -- VPMASKMOVQ
  | .b64 => vector .p66 0x0F388E [vex [.avx2] .w1] x  -- VPMASKMOVQ
  | .b64 => vectorIf [.only64] .pF3 0x056F [evex [.avx10, .movrs] .w1 .fullMem] x  -- VMOVRSQ
  | .b64 => vectorIf [.w .size64] .p66 0x0F3A16 (only128 .sse41 [.avx512dq] .wig 8) x  -- PEXTRQ
  | .b64 => vectorIf [.w .size64] .p66 0x0F3A22 (only128 .sse41 [.avx512dq] .wig 8) x  -- PINSRQ
  | .b64 => vectorIf [.w .size64] .p66 0x0F6E (only128 .sse2 [] .wig 8) x  -- MOVQ
  | .b64 => vectorIf [.w .size64] .p66 0x0F7E (only128 .sse2 [] .wig 8) x  -- MOVQ
  | .b64 => vectorIf [c] .p66 0x0FD6 (only128 .sse2 [] .w1 8) x  -- MOVQ
  | .b64 => vectorIf [c] .pF2 (0x0F00 + code) [sse [.sse2], vexAvx, evexScalar64] x  -- MOVSD
  | .b64 => vectorIf [c] .pF3 0x0F7E (only128 .sse2 [] .w1 8) x  -- MOVQ
  | .b64, .b32 => vector .p66 0x0F3890 [evex [] .w1 (.bytes 8)] x  -- VPGATHERDQ
  | .b64, .b32 => vector .p66 0x0F3890 [vex [.avx2] .w1] x  -- VPGATHERDQ
  | .b64, .b32 => vector .p66 0x0F38A0 [evex [] .w1 (.bytes 8)] x  -- VPSCATTERDQ
  | .b64, .b64 => vector .p66 0x0F3891 [evex [] .w1 (.bytes 8)] x  -- VPGATHERQQ
  | .b64, .b64 => vector .p66 0x0F3891 [vex [.avx2] .w1] x  -- VPGATHERQQ
  | .b64, .b64 => vector .p66 0x0F38A1 [evex [] .w1 (.bytes 8)] x  -- VPSCATTERQQ
  | .b64, .v128 =>  -- VEXTRACTI128 VEXTRACTI64X2
  | .b64, .v128 =>  -- VINSERTI128 VINSERTI64X2
  | .b64, .v256 => vector .p66 0x0F3A3A [evex512 [] .w1 (.bytes 32)] x  -- VINSERTI64X4
  | .b64, .v256 => vector .p66 0x0F3A3B [evex512 [] .w1 (.bytes 32)] x  -- VEXTRACTI64X4
  | .b8 => vector .p66 0x0F3A14 (only128 .sse41 [.avx512bw] .wig 1) x  -- PEXTRB
  | .b8 => vector .p66 0x0F3A20 (only128 .sse41 [.avx512bw] .wig 1) x  -- PINSRB
  | .b8 => vectorIf [.only64] .pF2 0x056F [evex [.avx10, .movrs] .w0 .fullMem] x  -- VMOVRSB
  | .double => vector .p66 0x0F382D [vex [.avx] .w0] x  -- VMASKMOVPD
  | .double => vector .p66 0x0F382F [vex [.avx] .w0] x  -- VMASKMOVPD
  | .double, .b32 => vector .p66 0x0F3892 [evex [] .w1 (.bytes 8)] x  -- VGATHERDPD
  | .double, .b32 => vector .p66 0x0F3892 [vex [.avx2] .w1] x  -- VGATHERDPD
  | .double, .b32 => vector .p66 0x0F38A2 [evex [] .w1 (.bytes 8)] x  -- VSCATTERDPD
  | .double, .b64 => vector .p66 0x0F3893 [evex [] .w1 (.bytes 8)] x  -- VGATHERQPD
  | .double, .b64 => vector .p66 0x0F3893 [vex [.avx2] .w1] x  -- VGATHERQPD
  | .double, .b64 => vector .p66 0x0F38A3 [evex [] .w1 (.bytes 8)] x  -- VSCATTERQPD
  | .double, .v128 =>  -- VEXTRACTF128 VEXTRACTF64X2
  | .double, .v128 =>  -- VINSERTF128 VINSERTF64X2
  | .double, .v256 => vector .p66 0x0F3A1A [evex512 [] .w1 (.bytes 32)] x  -- VINSERTF64X4
  | .double, .v256 => vector .p66 0x0F3A1B [evex512 [] .w1 (.bytes 32)] x  -- VEXTRACTF64X4
  | .duplicateHalf .high x =>  -- MOVSHDUP
  | .duplicateHalf .low x =>  -- MOVSLDUP
  | .extractps e dst src index =>
  | .extrq dst control => vector .p66 0x0F79 [sse [.sse4a]] [vecReg dst, vecRm control]
  | .extrqImm dst width index =>  -- EXTRQ
  | .insertps x src dst zeroed =>
  | .insertq dst src => vector .pF2 0x0F79 [sse [.sse4a]] [vecReg dst, vecRm src]
  | .insertqImm dst src width index =>  -- INSERTQ
  | .lddqu f dst src =>
  | .maskmovdqu e s asz src mask =>
  | .mov a lane f dst (.mem src) => vecLoad [form masking f, vecReg dst, vecMem (.mem src)] a lane
  | .mov a lane f dst (.reg src) =>
  | .movddup x => vector .pF2 0x0F12 [sse [.sse3], vexAvx, evex [] .w1 .movddup] [unary vecMem x]
  | .movFromInt e lane dst src =>
  | .movHalf .double .high x =>  -- MOVHPD
  | .movHalf .double .low x =>  -- MOVLPD
  | .movHalf .single .high x =>  -- MOVHPS MOVLHPS
  | .movHalf .single .low x =>  -- MOVLPS MOVHLPS
  | .movHalfStore .double .high e dst src =>  -- MOVHPD
  | .movHalfStore .double .low e dst src =>  -- MOVLPD
  | .movHalfStore .single .high e dst src =>  -- MOVHPS
  | .movHalfStore .single .low e dst src =>  -- MOVLPS
  | .movLowest e lane dst src =>
  | .movmsk .b32 f dst src =>  -- MOVMSKPS
  | .movmsk .b64 f dst src =>  -- MOVMSKPD
  | .movntdq f dst src =>
  | .movntdqa f dst src =>
  | .movntp .double f dst src =>  -- MOVNTPD
  | .movntp .single f dst src =>  -- MOVNTPS
  | .movntScalar .b32 dst src => vector .pF3 0x0F2B [sse [.sse4a]] [mem dst, vecReg src]  -- MOVNTSS
  | .movntScalar .b64 dst src => vector .pF2 0x0F2B [sse [.sse4a]] [mem dst, vecReg src]  -- MOVNTSD
  | .movScalar lane x =>
  | .movScalarLoad lane f dst src =>
  | .movScalarStore lane f dst src =>
  | .movStore a lane f dst src => vecStore .memory [form mergeMask f, mem dst, vecReg src] a lane
  | .movToInt e lane dst src =>
  | .narrow how widths x => narrow [vecDest x] how widths
  | .pextr e .b16 (.reg dst) src index =>
  | .pextr e lane dst src index => pextr [encoding e, gprMem dst, vecReg src, imm8 index] lane
  | .pinsr lane x index => pinsr [mergeInto gprMem x, imm8 index] lane
  | .pmovmskb f dst src =>
  | .saturate .signed, .bd => vector .pF3 0x0F3821 [evex [] .w0 .quarterMem] x  -- VPMOVSDB
  | .saturate .signed, .bq => vector .pF3 0x0F3822 [evex [] .w0 .eighthMem] x  -- VPMOVSQB
  | .saturate .signed, .bw => vector .pF3 0x0F3820 [evex [.avx512bw] .w0 .halfMem] x  -- VPMOVSWB
  | .saturate .signed, .dq => vector .pF3 0x0F3825 [evex [] .w0 .halfMem] x  -- VPMOVSQD
  | .saturate .signed, .wd => vector .pF3 0x0F3823 [evex [] .w0 .halfMem] x  -- VPMOVSDW
  | .saturate .signed, .wq => vector .pF3 0x0F3824 [evex [] .w0 .quarterMem] x  -- VPMOVSQW
  | .saturate .unsigned, .bd => vector .pF3 0x0F3811 [evex [] .w0 .quarterMem] x  -- VPMOVUSDB
  | .saturate .unsigned, .bq => vector .pF3 0x0F3812 [evex [] .w0 .eighthMem] x  -- VPMOVUSQB
  | .saturate .unsigned, .bw => vector .pF3 0x0F3810 [evex [.avx512bw] .w0 .halfMem] x  -- VPMOVUSWB
  | .saturate .unsigned, .dq => vector .pF3 0x0F3815 [evex [] .w0 .halfMem] x  -- VPMOVUSQD
  | .saturate .unsigned, .wd => vector .pF3 0x0F3813 [evex [] .w0 .halfMem] x  -- VPMOVUSDW
  | .saturate .unsigned, .wq => vector .pF3 0x0F3814 [evex [] .w0 .quarterMem] x  -- VPMOVUSQW
  | .signed, .bd => vector .p66 0x0F3821 [sinceSse41, evex [] .wig .quarterMem] x  -- PMOVSXBD
  | .signed, .bq => vector .p66 0x0F3822 [sinceSse41, evex [] .wig .eighthMem] x  -- PMOVSXBQ
  | .signed, .bw => vector .p66 0x0F3820 [sinceSse41, evex [.avx512bw] .wig .halfMem] x  -- PMOVSXBW
  | .signed, .dq => vector .p66 0x0F3825 [sinceSse41, evex [] .w0 .halfMem] x  -- PMOVSXDQ
  | .signed, .wd => vector .p66 0x0F3823 [sinceSse41, evex [] .wig .halfMem] x  -- PMOVSXWD
  | .signed, .wq => vector .p66 0x0F3824 [sinceSse41, evex [] .wig .quarterMem] x  -- PMOVSXWQ
  | .single => vector .p66 0x0F382C [vex [.avx] .w0] x  -- VMASKMOVPS
  | .single => vector .p66 0x0F382E [vex [.avx] .w0] x  -- VMASKMOVPS
  | .single, .b32 => vector .p66 0x0F3892 [evex [] .w0 (.bytes 4)] x  -- VGATHERDPS
  | .single, .b32 => vector .p66 0x0F3892 [vex [.avx2] .w0] x  -- VGATHERDPS
  | .single, .b32 => vector .p66 0x0F38A2 [evex [] .w0 (.bytes 4)] x  -- VSCATTERDPS
  | .single, .b64 => vector .p66 0x0F3893 [evex [] .w0 (.bytes 4)] x  -- VGATHERQPS
  | .single, .b64 => vector .p66 0x0F3893 [vex [.avx2] .w0] x  -- VGATHERQPS
  | .single, .b64 => vector .p66 0x0F38A3 [evex [] .w0 (.bytes 4)] x  -- VSCATTERQPS
  | .single, .v128 => vector .p66 0x0F3A18 [evex256Up [] .w0 (.bytes 16)] x  -- VINSERTF32X4
  | .single, .v128 => vector .p66 0x0F3A19 [evex256Up [] .w0 (.bytes 16)] x  -- VEXTRACTF32X4
  | .single, .v256 => vector .p66 0x0F3A1A [evex512 [.avx512dq] .w0 (.bytes 32)] x  -- VINSERTF32X8
  | .single, .v256 => vector .p66 0x0F3A1B [evex512 [.avx512dq] .w0 (.bytes 32)] x  -- VEXTRACTF32X8
  | .truncate, .bd => vector .pF3 0x0F3831 [evex [] .w0 .quarterMem] x  -- VPMOVDB
  | .truncate, .bq => vector .pF3 0x0F3832 [evex [] .w0 .eighthMem] x  -- VPMOVQB
  | .truncate, .bw => vector .pF3 0x0F3830 [evex [.avx512bw] .w0 .halfMem] x  -- VPMOVWB
  | .truncate, .dq => vector .pF3 0x0F3835 [evex [] .w0 .halfMem] x  -- VPMOVQD
  | .truncate, .wd => vector .pF3 0x0F3833 [evex [] .w0 .halfMem] x  -- VPMOVDW
  | .truncate, .wq => vector .pF3 0x0F3834 [evex [] .w0 .quarterMem] x  -- VPMOVQW
  | .unaligned, .b16 => vector .pF2 0x0F6F [evex [.avx512bw] .w1 .fullMem] x  -- VMOVDQU16
  | .unaligned, .b16 => vectorIf [c] .pF2 0x0F7F [evex [.avx512bw] .w1 .fullMem] x  -- VMOVDQU16
  | .unaligned, .b32 => vector .pF3 0x0F6F [evex [] .w0 .fullMem] x  -- VMOVDQU32
  | .unaligned, .b32 => vectorIf [c] .pF3 0x0F7F [evex [] .w0 .fullMem] x  -- VMOVDQU32
  | .unaligned, .b64 => vector .pF3 0x0F6F (wholeVector .sse2 .w1) x  -- MOVDQU VMOVDQU64
  | .unaligned, .b64 => vectorIf [c] .pF3 0x0F7F (wholeVector .sse2 .w1) x  -- MOVDQU VMOVDQU64
  | .unaligned, .b8 => vector .pF2 0x0F6F [evex [.avx512bw] .w0 .fullMem] x  -- VMOVDQU8
  | .unaligned, .b8 => vectorIf [c] .pF2 0x0F7F [evex [.avx512bw] .w0 .fullMem] x  -- VMOVDQU8
  | .unaligned, .double => vector .p66 0x0F10 (wholeVector .sse2 .w1) x  -- MOVUPD
  | .unaligned, .double => vectorIf [c] .p66 0x0F11 (wholeVector .sse2 .w1) x  -- MOVUPD
  | .unaligned, .single => vector .np 0x0F10 (wholeVector .sse .w0) x  -- MOVUPS
  | .unaligned, .single => vectorIf [c] .np 0x0F11 (wholeVector .sse .w0) x  -- MOVUPS
  | .unsigned, .bd => vector .p66 0x0F3831 [sinceSse41, evex [] .wig .quarterMem] x  -- PMOVZXBD
  | .unsigned, .bq => vector .p66 0x0F3832 [sinceSse41, evex [] .wig .eighthMem] x  -- PMOVZXBQ
  | .unsigned, .bw =>  -- PMOVZXBW
  | .unsigned, .dq => vector .p66 0x0F3835 [sinceSse41, evex [] .w0 .halfMem] x  -- PMOVZXDQ
  | .unsigned, .wd => vector .p66 0x0F3833 [sinceSse41, evex [] .wig .halfMem] x  -- PMOVZXWD
  | .unsigned, .wq => vector .p66 0x0F3834 [sinceSse41, evex [] .wig .quarterMem] x  -- PMOVZXWQ
  | .vextract lane block x index => vextract [vecDest x, imm8 index] lane block
  | .vgather lane index l dst src k =>
  | .vgatherVex lane index l dst src mask =>
  | .vinsert lane block x index => vinsert [packed vecMem x, imm8 index] lane block
  | .vmaskmovLoad lane l dst mask src =>
  | .vmaskmovStore lane l dst mask src =>
  | .vmovrs lane l k dst src => vmovrs [length l, masking k, vecReg dst, mem src] lane
  | .vscatter lane index l dst src k =>
  | .widen sign widths x => widen [unary vecMem x] sign widths
  | _, _ => []
  | _, _ => []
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
/-! Forms of vector moves.
/-- A 128-bit instruction whose memory operand has `bytes` bytes. `wide` and `w` are for EVEX
/-- Loads have the last opcode byte 10 and stores 11. -/
@[expose] public section
def fromInt (x : List Operands) : Size16Up → List Form
def lowestLoad (c : When) (x : List Operands) : Size16Up → List Form
def lowestStore (c : When) (x : List Operands) : Size16Up → List Form
def narrow (x : List Operands) : Narrowing → Widths → List Form
def only128 (legacy : Feature) (wide : List Feature) (w : WBit) (bytes : Nat) : List Encodings :=
def pextr (x : List Operands) : Size → List Form
def pinsr (x : List Operands) : Size → List Form
def scalarMove (code : Nat) (c : When) (x : List Operands) : Size16Up → List Form
def simdMoveForms : SimdMove → List Form
def since10v2 (bytes : Nat) : List Encodings :=
def toInt (x : List Operands) : Size16Up → List Form
def vecLoad (x : List Operands) : Alignment → Lane → List Form
def vecStore (c : When) (x : List Operands) : Alignment → Lane → List Form
def vextract (x : List Operands) : Lane32Up → VexLength → List Form
def vgather (x : List Operands) : Lane32Up → Size32Up → List Form
def vgatherVex (x : List Operands) : Lane32Up → Size32Up → List Form
def vinsert (x : List Operands) : Lane32Up → VexLength → List Form
def vmaskmovLoad (x : List Operands) : Lane32Up → List Form
def vmaskmovStore (x : List Operands) : Lane32Up → List Form
def vmovrs (x : List Operands) : Size → List Form
def vscatter (x : List Operands) : Lane32Up → Size32Up → List Form
def wholeVector (legacy : Feature) (w : WBit) : List Encodings :=
def widen (x : List Operands) : Sign → Widths → List Form
end X86.Encode
Modified from the data files of Intel XED, Copyright (c) 2016-2024 Intel Corporation (NOTICE). -/
module
namespace X86.Encode
only. -/
open Insn Decode
public import X86.Encode.SimdField
