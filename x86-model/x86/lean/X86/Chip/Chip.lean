-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
module

public import X86.Config.Config

/-! Families of server processors, each named by the CPUID signature of one part. Other products
that report the same model are not members. -/

@[expose] public section
namespace X86

inductive Chip
  /-- Xeon: Skylake-SP, Cascade Lake-SP, Ice Lake-SP, Sapphire and Emerald Rapids, and Granite
  Rapids-SP or -AP. -/
  | skylake | cascadeLake | iceLake | sapphireRapids | emeraldRapids | graniteRapids
  /-- EPYC 7001, 7002, 7003, 9004 and 9005, without the parts with dense cores. -/
  | zen1 | zen2 | zen3 | zen4 | zen5
  deriving DecidableEq

def Vendor.chips : Vendor → List Chip
  | .intel => [.skylake, .cascadeLake, .iceLake, .sapphireRapids, .emeraldRapids, .graniteRapids]
  | .amd => [.zen1, .zen2, .zen3, .zen4, .zen5]

def Chip.isIntel (c : Chip) : Bool := Vendor.intel.chips.contains c

