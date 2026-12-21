-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
module

public import X86User.Machine.Interface

/-! The outside world as an I/O automaton with state `ω`. Requests and notices are its inputs,
replies, samples and acts its outputs. -/

@[expose] public section
namespace X86.User

/-- A world with state `ω`. -/
structure World (I : Interface) (ω : Type) where
  /-- The first states, if the first process has this number. -/
  Initial : (process : U64) → ω → Prop
  /-- It takes in requests and notices. -/
  input : ω → Event I → ω
  /-- It describes what this request may lead to. This must hold whenever the thread waits for a
  reply, which may be before the request shows or with no request at all. -/
  describes : ω → (thread : Nat) → I.Request → Bool
  Replies : ω → (thread : Nat) → (q : I.Request) → I.Reply q → ω → Prop
  /-- A reply is sure to come. -/
  willReply : ω → (thread : Nat) → I.Request → Bool
