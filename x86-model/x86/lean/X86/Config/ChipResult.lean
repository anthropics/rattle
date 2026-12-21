-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
module

/-! Results that the manuals only bound, leave undefined or give in two ways. -/

@[expose] public section
namespace X86

inductive ChipResult
  | rcp | rsqrt | rcp14 | rsqrt14 | rcpBf16 | rsqrtBf16
  | sin | cos | tan | atan | exp2m1 | log2 | log2p1
  -- The two results of FSINCOS.
  | pairedSin | pairedCos
  -- One bit each, set if the processor reads the manual this way.
  /-- The x87 functions are only as accurate as promised. SDM 1 8.3.10, APM 1 6.4.5.1. -/
  | looseFunctions
  /-- An FP8 tile product keeps a denormal old result. ISE TDPBF8PS against 3.2. -/
  | tileSumKeepsDenormal
  /-- A BF16 result is flushed if it is tiny before rounding. AVX10.2 ch. 7 is silent. -/
  | bf16FlushesEarly
  /-- A BF16 denormal has the significand of a power of two. AVX10.2 7.8. -/
  | bf16DenormalScaled
  /-- BF16 infinity reduces to NaN. AVX10.2 7.13. -/
  | bf16InfinityInvalid
  /-- An infinite BF16 power does not override a quiet NaN. AVX10.2 7.16. -/
  | bf16ScaleKeepsNan
