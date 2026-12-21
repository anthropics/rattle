




    ∃ y, x.pages.get p = some y ∧ y.frame = m.frame :=
  have ⟨y, found, e⟩ := Option.map_eq_some_iff.1 mapped
  ⟨y, found, e ▸ rfl⟩
-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-! Each mapping of an address space comes from a page of the process. -/
@[expose] public section
end X86.User.Linux
module
namespace X86.User.Linux
public import X86.Proofs.Bytes
public import X86User.Linux.Kernel
theorem State.held {x : State} {p m} (mapped : x.space.get p = some m) :
