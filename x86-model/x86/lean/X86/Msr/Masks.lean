-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
module

public import X86.Sem.Fault

/-! Masks for system registers. -/

@[expose] public section
namespace X86

/-- The bits whose feature is present. -/
def CpuModel.bitsFor (c : CpuModel) (bits : List (Nat × Feature)) : Bits 64 :=
  Bits.ofFlags 64 (bits.map fun x => (x.1, c.has x.2))

/-- A physical address whose low `zeros` bits are clear. -/
def CpuModel.aligned (c : CpuModel) (zeros : Nat) (a : Bits 64) : Bool :=
  a.field 0 zeros == 0 && a >>> c.physBits == 0#64

namespace Insn
open Sem

