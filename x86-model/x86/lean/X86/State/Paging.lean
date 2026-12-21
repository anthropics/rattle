-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
module

public import X86.State.Control
public import X86.State.GuestSpace

/-! The registers that address translation reads. SDM 3A 5.1, APM 2 5.1. -/

@[expose] public section
namespace X86

structure Paging where
  cr0 : Cr0
  cr3 : Cr3
  cr4 : Cr4
  efer : Efer
  pat : Bits 64
  (pkru pkrs : Bits 32)
  inGuest : Bool
  guest : GuestSpace
