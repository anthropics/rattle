






    leases := (x.leases c.vmx.regionBytes).map (·.seeing memory) }
    mode := .vmxRoot { x with left := [] }
    x.active.flatMap fun v => [⟨v.1 + 3, 1, false, []⟩, ⟨v.1 + 8, size - 8, true, []⟩]
  { Virt.initial with
  { x with seen := (List.range' x.start x.size).map fun a => (a, memory.get a) }
  ⟨x.region, 4, false, []⟩ :: ⟨x.region + 4, size - 4, true, []⟩ ::
-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-! What an Intel host holds when a run starts in VMX root operation. SDM 3C 27.1 and 27.11. -/
/-- A processor that is in root operation when the run starts, with no record of earlier exits. -/
/-- The lease, with all its bytes seen as `memory` holds them. -/
/-- The leases of VMXON and VMPTRLD, on regions of `size` bytes. -/
@[expose] public section
def Lease.seeing (x : Lease) (memory : Contents) : Lease :=
def Virt.ofRoot (x : VmxRoot) (c : CpuModel) (memory : Contents) : Virt :=
def VmxRoot.leases (x : VmxRoot) (size : Nat) : List Lease :=
end X86
module
namespace X86
public import X86.Msr.VmxSupport
