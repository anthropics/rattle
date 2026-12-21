-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
module

public import X86.Msr.MsrSpec
public import X86.Sem.Registers

/-! The MSRs that set up user interrupts. SDM 3A 9.3.2. -/

@[expose] public section
namespace X86.Insn
open Sem

inductive UintrMsr | uirr | handler | stackAdjust | misc | upid | uitt

namespace UintrMsr

def ofIndex (index : Bits 32) : Option UintrMsr :=
  [(0x985#32, uirr), (0x986#32, .handler), (0x987#32, .stackAdjust), (0x988#32, .misc),
   (0x989#32, .upid), (0x98A#32, .uitt)].lookup index

def read (u : Uintr) : UintrMsr → Bits 64
  | .uirr => u.uirr
  | .handler => u.handler
  | .stackAdjust => u.stackAdjust
  | .misc => Bits.zext 64 (u.uinv ++ u.uittSize)
  | .upid => u.upidAddr
  | .uitt => u.uittAddr

