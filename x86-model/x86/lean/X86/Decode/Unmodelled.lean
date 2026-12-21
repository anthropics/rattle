









    || (!c.has .clflushopt && h.opcodeKey == 0x0FAE)
    || (c.hidesFma4 && h.encoding != .evex && h.amongFma4)
  c.hasLaterAvx10 || (retiredFeatures.any c.has && h.amongOmitted c)
  match h.encoding with
  | .evex => h.map == 2 && xeonPhiFeatures.any c.has
  | .invalid => if omits then .unmodelled else .invalid
  | .legacy => [0x8F, 0x0F0E, 0x0F0F].contains h.opcodeKey
  | .mayReject d rest => .mayReject d (unlessOmitted omits rest)
  | .next k => .next fun b => unlessOmitted omits (k b)
  | .reserved d rest => .reserved d (unlessOmitted omits rest)
  | .vex => h.map == 3
  | p => p
-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-! Opcodes that may belong to extensions the model omits. -/
/-- Rejected bytes may be valid in an extension that the model omits. -/
/-- Retired extensions. -/
/-- The span of AMD's FMA4 opcodes, with the string comparisons that lie inside it. -/
/-- Where retired extensions had opcodes: the XOP prefix, 3DNow!, VEX map 3 (FMA4 and XOP) and EVEX
/-- Whether the processor may give this opcode a meaning that the model omits. Those without
@[expose] public section
CLFLUSHOPT may ignore prefixes that later select other forms of `0F AE`. -/
def Head.amongFma4 (h : Head) : Bool := 0x0F3A5C ≤ᵇ h.opcodeKey && h.opcodeKey ≤ᵇ 0x0F3A7F
def Head.amongOmitted (h : Head) (c : CpuModel) : Bool :=
def Head.mayBeOmitted (h : Head) (c : CpuModel) : Bool :=
def retiredFeatures : List Feature := [.xop, .lwp, .fma4, .tbm, .amd3dNow] ++ xeonPhiFeatures
def unlessOmitted {α : Type} (omits : Bool) : Parser α → Parser α
def xeonPhiFeatures : List Feature := [.avx512pf, .avx512er, .avx512x4vnniw, .avx512x4fmaps]
end X86.Decode
map 2 (Xeon Phi). -/
module
namespace X86.Decode
public import X86.Decode.Head
