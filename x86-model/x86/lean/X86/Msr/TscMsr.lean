-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
module

public import X86.Msr.MsrSpec
public import X86.Machine.ApicRules

/-! The time-stamp counter (APM 2 13.2.4) and its adjustment. A write to either moves both by the
same amount, and leaves the clock itself alone. SDM 3B 20.17.3. -/

@[expose] public section
namespace X86.Insn
open Sem

inductive TscMsr | tsc | tscAdjust

namespace TscMsr

def index : TscMsr → Bits 32
  | tsc => 0x10#32
  | tscAdjust => 0x3B#32

