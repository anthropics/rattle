-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
module

public import X86.Msr.MsrSpec
public import X86.Msr.Masks

/-! The MSRs that set up URDMSR, UWRMSR and ENQCMD. SDM 4 Table 2-2. -/

@[expose] public section
namespace X86.Insn
open Sem

inductive MiscMsr | userMsrCtl | pasid

namespace MiscMsr

def ofIndex (index : Bits 32) : Option MiscMsr :=
  [(0x1C#32, userMsrCtl), (0xD93#32, pasid)].lookup index

def feature : MiscMsr → Feature
  | userMsrCtl => .userMsr
  | pasid => .enqcmd

