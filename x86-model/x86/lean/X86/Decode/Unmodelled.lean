-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
module

public import X86.Decode.Head

/-! Opcodes that may belong to extensions the model omits. -/

@[expose] public section
namespace X86.Decode

def xeonPhiFeatures : List Feature := [.avx512pf, .avx512er, .avx512x4vnniw, .avx512x4fmaps]

/-- Retired extensions. -/
def retiredFeatures : List Feature := [.xop, .lwp, .fma4, .tbm, .amd3dNow] ++ xeonPhiFeatures

/-- Where retired extensions had opcodes: the XOP prefix, 3DNow!, VEX map 3 (FMA4 and XOP) and EVEX
map 2 (Xeon Phi). -/
def Head.amongOmitted (h : Head) (c : CpuModel) : Bool :=
  match h.encoding with
  | .legacy => [0x8F, 0x0F0E, 0x0F0F].contains h.opcodeKey
  | .vex => h.map == 3
