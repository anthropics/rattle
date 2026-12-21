-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
module

public import X86.Base.Address

/-! The types that an operating system supplies, and the events of a trace. -/

@[expose] public section
namespace X86.User

abbrev U64 := Bits 64

inductive OrError (α : Type)
  | error (number : Nat)
  | ok (a : α)

/-- What a kernel exchanges with the world, and what its specification leaves open. -/
structure Interface where
  /-- What the kernel asks of the world for a thread. -/
  Request : Type
  Reply : Request → Type
  /-- Others may have written buffers of the thread that awaits a reply to the request. `input` is
  what the call now finds in the data that it reads (`Pin.isLooseInput`). No reply follows. -/
  changed : Request → (input : List Byte) → Request
  /-- What the kernel tells the world. -/
  Notice : Type
  /-- What the world does unasked. -/
  Act : Type
