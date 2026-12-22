





    (write : Bits 64 → Sem Unit) : MsrSpec :=
  /-- True of the numbers from 800H to 8FFH. SDM 3A 13.12.2, APM 2 16.11. -/
  /-- What WRMSR adds to WRMSRNS. -/
  afterWrite : Sem Unit
  implemented : CpuModel → Bool
  needsX2Mode : Bool
  read : Regs → Sem (Bits 64)
  write : Bits 64 → Sem Unit
  ⟨implemented, read, write, false, serialize⟩
-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-! What RDMSR and WRMSR need to know about one register. -/
@[expose] public section
def MsrSpec.serializing (implemented : CpuModel → Bool) (read : Regs → Sem (Bits 64))
end X86.Insn
module
namespace X86.Insn
open Sem
public import X86.Sem.Access
public import X86.Sem.Fault
structure MsrSpec where
