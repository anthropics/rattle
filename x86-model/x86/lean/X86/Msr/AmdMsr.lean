-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
module

public import X86.Msr.MsrRule

/-! AMD's platform MSRs, under the names of APM 2 Table A-1 or of the guides for each family. -/

@[expose] public section
namespace X86.Insn

namespace AmdMsr
open MsrRule

def patchLevel : Nat := 0x8B
def tscRatio : Nat := 0xC0000104
def syscfg : Nat := 0xC0010010
def hwcr : Nat := 0xC0010015
def nbCfg : Nat := 0xC001001F
def vmCr : Nat := 0xC0010114
def vmHsavePa : Nat := 0xC0010117
def sevStatus : Nat := 0xC0010131
def osvw : MsrRange := ⟨0xC0010140, 0xC0010141⟩
def ppinCtl : Nat := 0xC00102F0
def cpuid7Features : Nat := 0xC0011002

def switches (c : CpuModel) : MsrTable :=
  [(constant, [.one patchLevel, .one sevStatus]),
   (status, [osvw]),
   (inert, [.one ppinCtl]),
   (partlyKnown 0#64 0#64, [.one syscfg]),
   (partlyKnown (c.bitsFor [(30, .retiredCounter), (35, .cpuidFaulting)])
     (bitsAt [0, 10, 18, 25, 27, 30, 33]), [.one hwcr]),
   ({ partlyKnown (bitsAt [46]) 0#64 with volatile := bitsAt [46] }, [.one nbCfg]),
   (partlyKnown 0#64 (c.bitsFor [(18, .rdseed)]), [.one cpuid7Features])]

/-- Redirecting INIT and locking or disabling SVM are not modelled. APM 2 15.30. -/
def virtualMachines (c : CpuModel) (r : Regs) : MsrTable :=
  let page := bitsBelow c.physBits &&& ~~~bitsBelow 12
  let defined := bitsBelow (if r.efer.svme then 4 else 5) ||| high32
  [({ control 0#64 defined with volatile := 2#64, unmodelled := bitsAt [1, 3, 4] }, [.one vmCr]),
   (control (page &&& bitsBelow c.plainBits) page, [.one vmHsavePa]),
   (if c.has .tscRatio then control (bitsBelow 40) (bitsBelow 40) else inert, [.one tscRatio])]

def virtSpecCtrl : Nat := 0xC001011F

def specCtrlBits : List (Nat × Feature) :=
  [(0, .amdIbrs), (1, .amdStibp), (2, .amdSsbd), (7, .amdPsfd)]

def speculation (c : CpuModel) : MsrTable :=
  [(control (c.bitsFor specCtrlBits) (bitsAt (specCtrlBits.map (·.1))), [.one specCtrl]),
   (command (c.bitsFor [(0, .amdIbpb), (7, .sbpb)]) (bitsAt [0, 7]), [.one predCmd]),
   (control (bitsAt [2]) everyBit, [.one virtSpecCtrl])]

def lsCfg : Nat := 0xC0011020
def fpCfg : Nat := 0xC0011028
def deCfg : Nat := 0xC0011029
def lsCfg2 : Nat := 0xC001102D
def bpCfg : Nat := 0xC001102E
def deCfg2 : Nat := 0xC00110E3

/-- The base and extended fields add up on every 64-bit processor. APM 3 E.3.2. -/
def family (c : CpuModel) : Nat := c.modelLeaf.eax.field 8 4 + c.modelLeaf.eax.field 20 8

def optionalBits (reg : Nat) (bits : List Nat) : MsrTable :=
  [(partlyKnown 0#64 (bitsAt bits), [.one reg])]

/-- The extended model field, which tells generations within a family apart. -/
def modelGroup (c : CpuModel) : Nat := c.modelLeaf.eax.field 16 4

/-- Bits that kernels set against speculation and the errata of docs/ERRATA.md. Family 17H is Zen 1
(groups 0 to 2) and Zen 2. 19H starts with Zen 3, and its groups 1 and 10 are Zen 4's servers. -/
def workarounds (c : CpuModel) : MsrTable :=
  if family c == 0x17 then
