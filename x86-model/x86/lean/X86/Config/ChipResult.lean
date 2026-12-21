



  -- A failed RDRAND, and CPUID above the last leaf.
  -- BSWAP of 16 bits, and what EXTRQ and INSERTQ leave outside the field.
  -- FBLD of a bad digit, the step of FPREM, and which NaN a dot product gives.
  -- Flags after MOV CRn or DRn, after one that changes CR0 or CR4, and after 8086-mode VERW.
  -- OF after a rotate of a register by a constant.
  -- One bit each, set if the processor reads the manual this way.
  -- SHLD and SHRD by more than the width.
  -- The two results of FSINCOS.
  -- Undefined flags. `logic` is AND, OR, XOR and TEST.
  /-- A BF16 denormal has the significand of a power of two. AVX10.2 7.8. -/
  /-- A BF16 result is flushed if it is tiny before rounding. AVX10.2 ch. 7 is silent. -/
  /-- A denormal takes no bias. AVX10.2 3.2.2 against 9.3. -/
  /-- An FP8 tile product keeps a denormal old result. ISE TDPBF8PS against 3.2. -/
  /-- An infinite BF16 power does not override a quiet NaN. AVX10.2 7.16. -/
  /-- BF16 infinity reduces to NaN. AVX10.2 7.13. -/
  /-- Saturation to BF8 spares infinity. AVX10.2 3.2.2 against 9.1. -/
  /-- Saturation to HF8 spares infinity. AVX10.2 3.2.2 against 9.1. -/
  /-- The biases of a conversion to FP8 are adjacent bytes. AVX10.2 9.3. -/
  /-- The x87 functions are only as accurate as promised. SDM 1 8.3.10, APM 1 6.4.5.1. -/
  | aaa | aas | daa | das | aam | aad
  | badDecimal | remainderStep | dotNan
  | bf16DenormalScaled
  | bf16FlushesEarly
  | bf16InfinityInvalid
  | bf16ScaleKeepsNan
  | bf8SparesInfinity
  | biasesAdjacent
  | biasSkipsDenormal
  | bitTest | bsf | bsr | tzcnt | lzcnt | blsi | blsmsk | blsr | andn | bextr | bzhi
  | bswap16 | extrq | insertq
  | controlMove | modeChange | realVerw
  | failedRandom | leafBeyond
  | hf8SparesInfinity
  | logic | mul | imul | div | idiv | shl | shr | sar | rol | ror | rcl | rcr | shld | shrd
  | longShld | longShrd
  | looseFunctions
  | pairedSin | pairedCos
  | rcp | rsqrt | rcp14 | rsqrt14 | rcpBf16 | rsqrtBf16
  | rolImm | rorImm
  | sin | cos | tan | atan | exp2m1 | log2 | log2p1
  | tileSumKeepsDenormal
-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-! Results that the manuals only bound, leave undefined or give in two ways. -/
@[expose] public section
end X86
inductive ChipResult
module
namespace X86
