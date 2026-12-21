





















     let sz ← branchOpSize
     let sz ← branchOpSize
     let sz ← opSize
     let sz ← opSize
     let sz ← opSize
     let sz ← opSize
     let sz ← opSize
     let sz ← opSize
     let sz ← opSize
     let sz ← opSize
     let sz ← opSizeOrByte
     let sz ← opSizeOrByte
     let sz ← opSizeOrByte
     let sz ← opSizeOrByte
     let sz ← opSizeOrByte
     let sz ← opSizeOrByte
     let sz ← opSizeOrByte
     let sz ← opSizeOrByte
     let sz ← opSizeOrByte
     let sz ← stackOpSize
     let sz ← stackOpSize
     op 0x90 [.mandatory .pF3, .rexB] (pure (.cache .pause)),  -- PAUSE
     require (!(← head).prefix67)
     return .arithmetic (.alu .add (← opSize).size (.inPlace (← rmwOperands byteImm)) .set),
     return .arithmetic (.alu .add (← opSizeOrByte) (.inPlace (.reg (← reg) (← rmSource))) .set),
     return .arithmetic (.alu .add (← opSizeOrByte) (.inPlace (← rmwOperands fullImm)) .set),
     return .arithmetic (.alu .add (← opSizeOrByte) (.inPlace (← rmwOperands regSource)) .set),
     return .arithmetic (.alu .add .b8 (.inPlace (← rmwOperands fullImm)) .set),
     return .arithmetic (.alu .add sz (.inPlace (.reg (.low .rax) (.imm (← imm sz)))) .set),
     return .arithmetic (.alu .and (← opSize).size (.inPlace (← rmwOperands byteImm)) .set),
     return .arithmetic (.alu .and (← opSizeOrByte) (.inPlace (.reg (← reg) (← rmSource))) .set),
     return .arithmetic (.alu .and (← opSizeOrByte) (.inPlace (← rmwOperands fullImm)) .set),
     return .arithmetic (.alu .and (← opSizeOrByte) (.inPlace (← rmwOperands regSource)) .set),
     return .arithmetic (.alu .and .b8 (.inPlace (← rmwOperands fullImm)) .set),
     return .arithmetic (.alu .and sz (.inPlace (.reg (.low .rax) (.imm (← imm sz)))) .set),
     return .arithmetic (.alu .or (← opSize).size (.inPlace (← rmwOperands byteImm)) .set),
     return .arithmetic (.alu .or (← opSizeOrByte) (.inPlace (.reg (← reg) (← rmSource))) .set),
     return .arithmetic (.alu .or (← opSizeOrByte) (.inPlace (← rmwOperands fullImm)) .set),
     return .arithmetic (.alu .or (← opSizeOrByte) (.inPlace (← rmwOperands regSource)) .set),
     return .arithmetic (.alu .or .b8 (.inPlace (← rmwOperands fullImm)) .set),
     return .arithmetic (.alu .or sz (.inPlace (.reg (.low .rax) (.imm (← imm sz)))) .set),
     return .arithmetic (.alu .sub (← opSize).size (.inPlace (← rmwOperands byteImm)) .set),
     return .arithmetic (.alu .sub (← opSizeOrByte) (.inPlace (.reg (← reg) (← rmSource))) .set),
     return .arithmetic (.alu .sub (← opSizeOrByte) (.inPlace (← rmwOperands fullImm)) .set),
     return .arithmetic (.alu .sub (← opSizeOrByte) (.inPlace (← rmwOperands regSource)) .set),
     return .arithmetic (.alu .sub .b8 (.inPlace (← rmwOperands fullImm)) .set),
     return .arithmetic (.alu .sub sz (.inPlace (.reg (.low .rax) (.imm (← imm sz)))) .set),
     return .arithmetic (.alu .xor (← opSize).size (.inPlace (← rmwOperands byteImm)) .set),
     return .arithmetic (.alu .xor (← opSizeOrByte) (.inPlace (.reg (← reg) (← rmSource))) .set),
     return .arithmetic (.alu .xor (← opSizeOrByte) (.inPlace (← rmwOperands fullImm)) .set),
     return .arithmetic (.alu .xor (← opSizeOrByte) (.inPlace (← rmwOperands regSource)) .set),
     return .arithmetic (.alu .xor .b8 (.inPlace (← rmwOperands fullImm)) .set),
     return .arithmetic (.alu .xor sz (.inPlace (.reg (.low .rax) (.imm (← imm sz)))) .set),
     return .arithmetic (.cmp (← opSizeOrByte) (← rmOperands fullImm)),
     return .arithmetic (.cmp sz (.reg (.low .rax) (.imm (← imm sz)))),
     return .arithmetic (.div .unsigned (← opSizeOrByte) (← rm) .set),
     return .arithmetic (.imulImm sz (← regGpr) (← rm) (← imm sz.size) .set),
     return .arithmetic (.imulImm sz (← regGpr) (← rm) (← signedImm8 sz.size) .set),
     return .arithmetic (.mul .unsigned (← opSizeOrByte) (← rm) .set),
     return .arithmetic (.not (← opSizeOrByte) (.inPlace (← rmwDest))),
     return .arithmetic (.test sz (.reg (.low .rax)) (.imm (← imm sz))),
     return .arithmetic (.unary .dec (← opSize).size (.inPlace (.reg (← opcodeReg))) .set)]
     return .arithmetic (.unary .dec (← opSizeOrByte) (.inPlace (← rmwDest)) .set),
     return .arithmetic (.unary .inc (← opSize).size (.inPlace (.reg (← opcodeReg))) .set),
     return .arithmetic (.unary .inc (← opSizeOrByte) (.inPlace (← rmwDest)) .set),
     return .arithmetic (.unary .neg (← opSizeOrByte) (.inPlace (← rmwDest)) .set),
     return .arithmetic (.withCarry .adc (← opSize).size (.inPlace (← rmwOperands byteImm))),
     return .arithmetic (.withCarry .adc (← opSizeOrByte) (.inPlace (.reg (← reg) (← rmSource)))),
     return .arithmetic (.withCarry .adc (← opSizeOrByte) (.inPlace (← rmwOperands fullImm))),
     return .arithmetic (.withCarry .adc (← opSizeOrByte) (.inPlace (← rmwOperands regSource))),
     return .arithmetic (.withCarry .adc .b8 (.inPlace (← rmwOperands fullImm))),
     return .arithmetic (.withCarry .adc sz (.inPlace (.reg (.low .rax) (.imm (← imm sz))))),
     return .arithmetic (.withCarry .sbb (← opSize).size (.inPlace (← rmwOperands byteImm))),
     return .arithmetic (.withCarry .sbb (← opSizeOrByte) (.inPlace (.reg (← reg) (← rmSource)))),
     return .arithmetic (.withCarry .sbb (← opSizeOrByte) (.inPlace (← rmwOperands fullImm))),
     return .arithmetic (.withCarry .sbb (← opSizeOrByte) (.inPlace (← rmwOperands regSource))),
     return .arithmetic (.withCarry .sbb .b8 (.inPlace (← rmwOperands fullImm))),
     return .arithmetic (.withCarry .sbb sz (.inPlace (.reg (.low .rax) (.imm (← imm sz))))),
     return .branch (.call sz (← signedFor sz.size)),
     return .branch (.callIndirect (← tracking) (← branchOpSize) (← rm)),
     return .branch (.jmp sz (← signedFor sz.size)),
     return .branch (.jmpabs (← unsigned 64)),
     return .branch (.jrcxz (← addressSize) (← branchOpSize) (← signedFor .b8)),
     return .branch (.loop .loop (← addressSize) (← branchOpSize) (← signedFor .b8)),
     return .branch (.loop .loope (← addressSize) (← branchOpSize) (← signedFor .b8)),
     return .branch (.loop .loope (← addressSize) (← branchOpSize) (← signedFor .b8)),
     return .branch (.loop .loopne (← addressSize) (← branchOpSize) (← signedFor .b8)),
     return .branch (.loop .loopne (← addressSize) (← branchOpSize) (← signedFor .b8)),
     return .exchange (.xchg (← opSize).size (.reg (← opcodeReg)) (.low .rax)),
     return .exchange (.xchg (← opSize).size (.reg (← opcodeReg)) (.low .rax)),
     return .exchange (.xchg (← opSize).size (.reg (← opcodeReg)) (.low .rax)),
     return .exchange (.xchg (← opSize).size (.reg (← opcodeReg)) (.low .rax)),
     return .far (.callFar sz (← farConstant sz.size)),
     return .far (.jmpFar sz (← farConstant sz.size)),
     return .move (.extend .signed (← opSize) (← regGpr) .b32 (← rm)),
     return .move (.extend .signed .b64 (← regGpr) .b32 (← rm)),
     return .move (.extend .signed sz (← regGpr) (if sz == .b16 then .b16 else .b32) (← rm)),
     return .move (.extend .signed sz (← regGpr) (if sz == .b16 then .b16 else .b32) (← rm)),
     return .move (.extend .signed sz .rax (halfOf sz) (.reg (.low .rax))),
     return .move (.mov (← opSizeOrByte) (.mem (← moffs) (.reg (.low .rax)))),
     return .move (.mov (← opSizeOrByte) (.reg (.low .rax) (.mem (← moffs)))),
     return .move (.mov sz.size (.reg (← opcodeReg) (.imm (← unsigned sz.bits))))]
     return .port (.outs (← portSize) (← dataSeg) (← addressSize) (← times))]
     return .shift (.carryRotate .left (← opSizeOrByte) (.inPlace (← rm)) (.imm (← imm8))),
     return .shift (.carryRotate .left (← opSizeOrByte) (.inPlace (← rm)) (.imm 1#8)),
     return .shift (.carryRotate .left (← opSizeOrByte) (.inPlace (← rm)) .cl),
     return .shift (.carryRotate .right (← opSizeOrByte) (.inPlace (← rm)) (.imm (← imm8))),
     return .shift (.carryRotate .right (← opSizeOrByte) (.inPlace (← rm)) (.imm 1#8)),
     return .shift (.carryRotate .right (← opSizeOrByte) (.inPlace (← rm)) .cl),
     return .shift (.shift .rol (← opSizeOrByte) (.inPlace (← rm)) (.imm (← imm8)) .set),
     return .shift (.shift .rol (← opSizeOrByte) (.inPlace (← rm)) (.imm 1#8) .set),
     return .shift (.shift .rol (← opSizeOrByte) (.inPlace (← rm)) .cl .set),
     return .shift (.shift .ror (← opSizeOrByte) (.inPlace (← rm)) (.imm (← imm8)) .set),
     return .shift (.shift .ror (← opSizeOrByte) (.inPlace (← rm)) (.imm 1#8) .set),
     return .shift (.shift .ror (← opSizeOrByte) (.inPlace (← rm)) .cl .set),
     return .shift (.shift .sar (← opSizeOrByte) (.inPlace (← rm)) (.imm (← imm8)) .set),
     return .shift (.shift .sar (← opSizeOrByte) (.inPlace (← rm)) (.imm 1#8) .set),
     return .shift (.shift .sar (← opSizeOrByte) (.inPlace (← rm)) .cl .set),
     return .shift (.shift .shl (← opSizeOrByte) (.inPlace (← rm)) (.imm (← imm8)) .set),
     return .shift (.shift .shl (← opSizeOrByte) (.inPlace (← rm)) (.imm (← imm8)) .set),
     return .shift (.shift .shl (← opSizeOrByte) (.inPlace (← rm)) (.imm 1#8) .set),
     return .shift (.shift .shl (← opSizeOrByte) (.inPlace (← rm)) (.imm 1#8) .set),
     return .shift (.shift .shl (← opSizeOrByte) (.inPlace (← rm)) .cl .set),
     return .shift (.shift .shl (← opSizeOrByte) (.inPlace (← rm)) .cl .set),
     return .shift (.shift .shr (← opSizeOrByte) (.inPlace (← rm)) (.imm (← imm8)) .set),
     return .shift (.shift .shr (← opSizeOrByte) (.inPlace (← rm)) (.imm 1#8) .set),
     return .shift (.shift .shr (← opSizeOrByte) (.inPlace (← rm)) .cl .set),
     return .stack (.push sz (.imm (← imm sz.size))),
     return .stack (.push sz (.imm (← signedImm8 sz.size))),
     return .string ⟨.cmps (← dataSeg) (← rep), ← opSizeOrByte, ← addressSize⟩,
     return .string ⟨.lods (← dataSeg) (← times), ← opSizeOrByte, ← addressSize⟩,
     return .string ⟨.movs (← dataSeg) (← times), ← opSizeOrByte, ← addressSize⟩,
     return .tsx (.xbegin (← signedFor (← opSize).size)),
   -- From memory AMD reads 32 bits at every operand size.
   -- Only 64-bit mode needs the feature.
   op 0x06 [.not64] do return .segment (.pushSeg (← stackOpSize) .es),  -- PUSH
   op 0x07 [.not64] do return .segment (.popSeg (← stackOpSize) .es),  -- POP
   op 0x0E [.not64] do return .segment (.pushSeg (← stackOpSize) .cs)]  -- PUSH
   op 0x16 [.not64] do return .segment (.pushSeg (← stackOpSize) .ss),  -- PUSH
   op 0x17 [.not64] do return .segment (.popSeg (← stackOpSize) .ss),  -- POP
   op 0x1E [.not64] do return .segment (.pushSeg (← stackOpSize) .ds),  -- PUSH
   op 0x1F [.not64] do return .segment (.popSeg (← stackOpSize) .ds)]  -- POP
   op 0x27 [.not64] (pure (.arithmetic (.decimalAdjust .sum))),  -- DAA
   op 0x2F [.not64] (pure (.arithmetic (.decimalAdjust .difference)))]  -- DAS
   op 0x37 [.not64] (pure (.arithmetic (.asciiAdjust .sum))),  -- AAA
   op 0x3F [.not64] (pure (.arithmetic (.asciiAdjust .difference)))]  -- AAS
   op 0x61 [.not64] do return .stack (.popa (← opSize16or32)),  -- POPA
   op 0x62 [.not64] do return .far (.bound (← opSize16or32) (← regGpr) (← mem)),  -- BOUND
   op 0x63 [.amd, .only64, .w .w0, .memory] do  -- MOVSXD
   op 0x63 [.intel, .only64, .w .w0, .memory] do  -- MOVSXD
   op 0x63 [.not64] do return .segment (.arpl (← rm) (← regGpr)),  -- ARPL
   op 0x63 [.only64, .w .w0, .register] do  -- MOVSXD
   op 0x63 [.only64, .w .w1] do  -- MOVSXD
   op 0x68 [] do  -- PUSH
   op 0x69 [] do  -- IMUL
   op 0x6A [] do  -- PUSH
   op 0x6B [] do  -- IMUL
   op 0x82 [.digit 0, .not64] do  -- ADD
   op 0x82 [.digit 1, .not64] do  -- OR
   op 0x82 [.digit 2, .not64] do  -- ADC
   op 0x82 [.digit 3, .not64] do  -- SBB
   op 0x82 [.digit 4, .not64] do  -- AND
   op 0x82 [.digit 5, .not64] do  -- SUB
   op 0x82 [.digit 6, .not64] do  -- XOR
   op 0x82 [.digit 7, .not64] do return .arithmetic (.cmp .b8 (← rmOperands fullImm)),  -- CMP
   op 0x83 [.digit 0] do  -- ADD
   op 0x83 [.digit 1] do  -- OR
   op 0x83 [.digit 2] do  -- ADC
   op 0x83 [.digit 3] do  -- SBB
   op 0x83 [.digit 4] do  -- AND
   op 0x83 [.digit 5] do  -- SUB
   op 0x83 [.digit 6] do  -- XOR
   op 0x83 [.digit 7] do return .arithmetic (.cmp (← opSize).size (← rmOperands byteImm)),  -- CMP
   op 0x8C [] do return .segment (.movFromSeg (← regMem16) (← segReg)),  -- MOV
   op 0x8D [] do return .move (.lea (← opSize) (← regGpr) (← mem)),  -- LEA
   op 0x8E [] do return .segment (.movToSeg (← loadableSeg) (← rm)),  -- MOV
   op 0x8F [.digit 0] do return .stack (.pop (← stackOpSize) (← rm))]  -- POP
   op 0x90 [.mandatory .pF2, .rexB] do  -- XCHG
   op 0x90 [.mandatory .pF3] (pure (.cache .pause)),  -- PAUSE
   op 0x90 [.noRep, .rexB] do  -- XCHG
   op 0x90 [] (pure (.move .nop)),  -- NOP
   op 0x98 [] do  -- CBW CWDE CDQE
   op 0x99 [] do return .move (.cwd (← opSize)),  -- CWD CDQ CQO
   op 0x9A [.not64] do  -- CALL
   op 0x9B [] (pure (.x87 .fwait)),  -- FWAIT
   op 0x9C [] do return .flag (.pushf (← stackOpSize)),  -- PUSHF
   op 0x9D [] do return .flag (.popf (← stackOpSize)),  -- POPF
   op 0x9E [.has .lahf] (pure (.flag .sahf)),  -- SAHF
   op 0x9E [.not64] (pure (.flag .sahf)),  -- SAHF
   op 0x9F [.has .lahf] (pure (.flag .lahf)),  -- LAHF
   op 0x9F [.not64] (pure (.flag .lahf))]  -- LAHF
   op 0xA1 [.mandatory .np, .rex2, .w .w0] do  -- JMPABS
   op 0xC2 [] do return .branch (.ret (← branchOpSize) (← unsigned 16)),  -- RET
   op 0xC3 [] do return .branch (.ret (← branchOpSize) 0#16),  -- RET
   op 0xC4 [.not64] do return .segment (.loadFar (← opSize) .es (← regGpr) (← mem)),  -- LES
   op 0xC5 [.not64] do return .segment (.loadFar (← opSize) .ds (← regGpr) (← mem)),  -- LDS
   op 0xC6 [.modrm 0xF8, .has .rtm] do return .tsx (.xabort (← imm8)),  -- XABORT
   op 0xC7 [.modrm 0xF8, .has .rtm] do  -- XBEGIN
   op 0xC8 [] do return .stack (.enter (← stackOpSize) (← unsigned 16) (← imm8)),  -- ENTER
   op 0xC9 [] do return .stack (.leave (← stackOpSize)),  -- LEAVE
   op 0xCA [] do return .far (.retFar (← opSize) (← unsigned 16)),  -- RET
   op 0xCB [] do return .far (.retFar (← opSize) 0#16),  -- RET
   op 0xCC [] (pure (.far .int3)),  -- INT3
   op 0xCD [] do return .far (.int (← imm8)),  -- INT
   op 0xCE [.not64] (pure (.far .into)),  -- INTO
   op 0xCF [] do return .far (.iret (← opSize))]  -- IRET
   op 0xD4 [.not64] do return .arithmetic (.aam (← imm8)),  -- AAM
   op 0xD5 [.not64] do return .arithmetic (.aad (← imm8)),  -- AAD
   op 0xD6 [.not64] (pure (.flag .salc)),  -- SALC
   op 0xD6 [.only64] (pure (.move .ud2)),  -- UDB
   op 0xD7 [] do return .move (.xlat (← dataSeg) (← addressSize))]  -- XLAT
   op 0xE0 [] do  -- LOOPNE
   op 0xE1 [.amd, .mandatory .pF2] do
   op 0xE1 [] do  -- LOOPE
   op 0xE2 [] do  -- LOOP
   op 0xE3 [] do  -- JRCXZ JCXZ JECXZ
   op 0xE8 [] do  -- CALL
   op 0xE9 [] do  -- JMP
   op 0xEA [.not64] do  -- JMP
   op 0xEB [] do return .branch (.jmp (← branchOpSize) (← signedFor .b8)),  -- JMP
   op 0xF4 [] (pure (.privileged .hlt)),  -- HLT
   op 0xF5 [] (pure (.flag .cmc)),  -- CMC
   op 0xF8 [] (pure (.flag .clc)),  -- CLC
   op 0xF9 [] (pure (.flag .stc)),  -- STC
   op 0xFA [] (pure (.flag .cli)),  -- CLI
   op 0xFB [] (pure (.flag .sti)),  -- STI
   op 0xFC [] (pure (.flag .cld)),  -- CLD
   op 0xFD [] (pure (.flag .std)),  -- STD
   op 0xFF [.digit 2] do  -- CALL
   op 0xFF [.digit 3] do return .far (.callFar (← opSize) (.mem (← mem))),  -- CALL
   op 0xFF [.digit 4] do return .branch (.jmpIndirect (← tracking) (← branchOpSize) (← rm)),  -- JMP
   op 0xFF [.digit 5] do return .far (.jmpFar (← opSize) (.mem (← mem))),  -- JMP
   op 0xFF [.digit 6] do return .stack (.push (← stackOpSize) (← rmSource))]  -- PUSH
   ops 0x02 2 [] do  -- ADD
   ops 0x04 2 [] do  -- ADD
   ops 0x08 2 [] do  -- OR
   ops 0x0A 2 [] do  -- OR
   ops 0x0C 2 [] do  -- OR
   ops 0x12 2 [] do  -- ADC
   ops 0x14 2 [] do  -- ADC
   ops 0x18 2 [] do  -- SBB
   ops 0x1A 2 [] do  -- SBB
   ops 0x1C 2 [] do  -- SBB
   ops 0x22 2 [] do  -- AND
   ops 0x24 2 [] do  -- AND
   ops 0x28 2 [] do  -- SUB
   ops 0x2A 2 [] do  -- SUB
   ops 0x2C 2 [] do  -- SUB
   ops 0x32 2 [] do  -- XOR
   ops 0x34 2 [] do  -- XOR
   ops 0x38 2 [] do return .arithmetic (.cmp (← opSizeOrByte) (← rmOperands regSource)),  -- CMP
   ops 0x3A 2 [] do return .arithmetic (.cmp (← opSizeOrByte) (.reg (← reg) (← rmSource))),  -- CMP
   ops 0x3C 2 [] do  -- CMP
   ops 0x48 8 [.not64] do  -- DEC
   ops 0x58 8 [] do return .stack (.pop (← stackOpSize) (.reg (← opcodeReg)))]  -- POP
   ops 0x6C 2 [] do return .port (.ins (← portSize) (← addressSize) (← times)),  -- INS
   ops 0x6E 2 [] do  -- OUTS
   ops 0x80 2 [.digit 1] do  -- OR
   ops 0x80 2 [.digit 2] do  -- ADC
   ops 0x80 2 [.digit 3] do  -- SBB
   ops 0x80 2 [.digit 4] do  -- AND
   ops 0x80 2 [.digit 5] do  -- SUB
   ops 0x80 2 [.digit 6] do  -- XOR
   ops 0x80 2 [.digit 7] do  -- CMP
   ops 0x84 2 [] do return .arithmetic (.test (← opSizeOrByte) (← rm) (← regSource)),  -- TEST
   ops 0x86 2 [] do return .exchange (.xchg (← opSizeOrByte) (← exchanged) (← reg)),  -- XCHG
   ops 0x88 2 [] do return .move (.mov (← opSizeOrByte) (← rmOperands regSource)),  -- MOV
   ops 0x8A 2 [] do return .move (.mov (← opSizeOrByte) (.reg (← reg) (← rmSource))),  -- MOV
   ops 0x91 7 [] do  -- XCHG
   ops 0xA2 2 [] do  -- MOV
   ops 0xA4 2 [] do  -- MOVS
   ops 0xA6 2 [] do  -- CMPS
   ops 0xA8 2 [] do  -- TEST
   ops 0xAA 2 [] do return .string ⟨.stos (← times), ← opSizeOrByte, ← addressSize⟩,  -- STOS
   ops 0xAC 2 [] do  -- LODS
   ops 0xAE 2 [] do return .string ⟨.scas (← rep), ← opSizeOrByte, ← addressSize⟩]  -- SCAS
   ops 0xB8 8 [] do  -- MOV
   ops 0xC0 2 [.digit 1] do  -- ROR
   ops 0xC0 2 [.digit 2] do  -- RCL
   ops 0xC0 2 [.digit 3] do  -- RCR
   ops 0xC0 2 [.digit 4] do  -- SHL
   ops 0xC0 2 [.digit 5] do  -- SHR
   ops 0xC0 2 [.digit 6] do  -- SHL
   ops 0xC0 2 [.digit 7] do  -- SAR
   ops 0xC6 2 [.digit 0] do return .move (.mov (← opSizeOrByte) (← rmOperands fullImm)),  -- MOV
   ops 0xD0 2 [.digit 1] do  -- ROR
   ops 0xD0 2 [.digit 2] do  -- RCL
   ops 0xD0 2 [.digit 3] do  -- RCR
   ops 0xD0 2 [.digit 4] do  -- SHL
   ops 0xD0 2 [.digit 5] do  -- SHR
   ops 0xD0 2 [.digit 6] do  -- SHL
   ops 0xD0 2 [.digit 7] do  -- SAR
   ops 0xD2 2 [.digit 0] do  -- ROL
   ops 0xD2 2 [.digit 1] do  -- ROR
   ops 0xD2 2 [.digit 2] do  -- RCL
   ops 0xD2 2 [.digit 3] do  -- RCR
   ops 0xD2 2 [.digit 4] do  -- SHL
   ops 0xD2 2 [.digit 5] do  -- SHR
   ops 0xD2 2 [.digit 6] do  -- SHL
   ops 0xD2 2 [.digit 7] do  -- SAR
   ops 0xE4 2 [] do return .port (.inPort (← portSize) (some (← imm8))),  -- IN
   ops 0xE6 2 [] do return .port (.outPort (← portSize) (some (← imm8))),  -- OUT
   ops 0xEC 2 [] do return .port (.inPort (← portSize) none),  -- IN
   ops 0xEE 2 [] do return .port (.outPort (← portSize) none)]  -- OUT
   ops 0xF6 2 [.digit 0] do return .arithmetic (.test (← opSizeOrByte) (← rm) (← fullImm)),  -- TEST
   ops 0xF6 2 [.digit 1] do return .arithmetic (.test (← opSizeOrByte) (← rm) (← fullImm)),  -- TEST
   ops 0xF6 2 [.digit 2] do  -- NOT
   ops 0xF6 2 [.digit 3] do  -- NEG
   ops 0xF6 2 [.digit 4] do  -- MUL
   ops 0xF6 2 [.digit 5] do return .arithmetic (.mul .signed (← opSizeOrByte) (← rm) .set),  -- IMUL
   ops 0xF6 2 [.digit 6] do  -- DIV
   ops 0xF6 2 [.digit 7] do return .arithmetic (.div .signed (← opSizeOrByte) (← rm) .set),  -- IDIV
   ops 0xFE 2 [.digit 0] do  -- INC
   ops 0xFE 2 [.digit 1] do  -- DEC
   reserved .pauseWithRexInvalid <|
  [op 0x60 [.not64] do return .stack (.pusha (← opSize16or32)),  -- PUSHA
  [op 0xE0 [.amd, .mandatory .pF3] do
  [op 0xF1 [] (pure (.far .int1)),  -- INT1
  [ops 0x00 2 [] do  -- ADD
  [ops 0x10 2 [] do  -- ADC
  [ops 0x20 2 [] do  -- AND
  [ops 0x30 2 [] do  -- XOR
  [ops 0x40 8 [.not64] do  -- INC
  [ops 0x50 8 [] do return .stack (.push (← stackOpSize) (.reg (← opcodeReg))),  -- PUSH
  [ops 0x70 16 [] do return .branch (.jcc (← cond) (← branchOpSize) (← signedFor .b8))]  -- Jcc
  [ops 0x80 2 [.digit 0] do  -- ADD
  [ops 0xA0 2 [.noRex2] do  -- MOV
  [ops 0xB0 8 [] do return .move (.mov .b8 (.reg (← opcodeReg) (.imm (← unsigned 8)))),  -- MOV
  [ops 0xC0 2 [.digit 0] do  -- ROL
  [ops 0xD0 2 [.digit 0] do  -- ROL
  [reserved .pauseWithRexInvalid <| op 0x90 [.amd, .mandatory .pF3, .rexB] do  -- XCHG
  row0x ++ row1x ++ row2x ++ row3x ++ row4x ++ row5x ++ row6x ++ row7x ++ row8x ++ row9x ++
  rowAx ++ rowBx ++ rowCx ++ rowDx ++ rowEx ++ rowFx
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
/-! One-byte opcodes. SDM 2D Table A-2.
/-- On AMD F3 makes E0 LOOPE, and F2 makes E1 LOOPNE. -/
/-- On Intel F3 90 is PAUSE even with REX.B. -/
@[expose] public section
def oneByteLines : List Line :=
def row0x : List Line :=
def row1x : List Line :=
def row2x : List Line :=
def row3x : List Line :=
def row4x : List Line :=
def row5x : List Line :=
def row6x : List Line :=
def row7x : List Line :=
def row8x : List Line :=
def row9x : List Line :=
def rowAx : List Line :=
def rowBx : List Line :=
def rowCx : List Line :=
def rowDx : List Line :=
def rowEx : List Line :=
def rowFx : List Line :=
end X86.Decode
Modified from the data files of Intel XED, Copyright (c) 2016-2024 Intel Corporation (NOTICE). -/
module
namespace X86.Decode
open Insn DecodeM Field
public import X86.Decode.GeneralField
public import X86.Decode.Line
