-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
module

public import X86.Msr.MsrSpec
public import X86.Msr.MsrSwitch
public import X86.Msr.XsaveOffsets

/-! The MSRs that control paging and long mode. SDM 3A 2.2.1, 5.6.2 and 14.12, APM 2 3.1.7. -/

@[expose] public section
namespace X86
open Sem

/-- Bits that exist only with a feature. -/
def Efer.optional : List (Nat × Feature) :=
  [(11, .nx), (12, .svm), (14, .fastFxsave), (15, .tce), (17, .mcommit),
   (18, .interruptibleWbinvd), (20, .upperAddressIgnore), (21, .automaticIbrs),
   (24, .enhancedTlbi)]

/-- SCE, LME and LMA. -/
def Efer.basic : Bits 64 := 0x501#64

/-- Bits 1 to 7. -/
def Efer.unused : Bits 64 := 0xFE#64

def Efer.implemented (c : CpuModel) : Bits 64 :=
  let lmsle := c.hasQuirk .extendedEfer && !c.has .noLongModeLimits
  (Efer.basic ||| c.bitsFor Efer.optional).setBit 13 lmsle

inductive Insn.PagingMsr | efer | pat | pkrs

namespace Insn.PagingMsr

def ofIndex (index : Bits 32) : Option PagingMsr :=
  [(0x277#32, pat), (0x6E1#32, pkrs), (0xC0000080#32, efer)].lookup index

def implemented (c : CpuModel) : PagingMsr → Bool
  | pkrs => c.has .pks
  | _ => true

def read (r : Regs) : PagingMsr → Bits 64
  | efer => r.efer.toBits
  | pat => r.pat
