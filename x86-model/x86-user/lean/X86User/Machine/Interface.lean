









  /-- How a run ends. -/
  /-- Others may have written buffers of the thread that awaits a reply to the request. `input` is
  /-- The acts that the model covers. Nothing is claimed after any other. -/
  /-- The answer to an instruction. -/
  /-- What a thread may load in place of its program. -/
  /-- What the kernel asks of the world for a thread. -/
  /-- What the kernel tells the world. -/
  /-- What the specification leaves to the kernel. -/
  /-- What the world does unasked. -/
  Act : Type
  allows : (c : Choice) → Answer c → Bool
  Answer : Choice → Type
  changed : Request → (input : List Byte) → Request
  Choice : Type
  modelled : Act → Bool
  Notice : Type
  Program : Type
  Reply : Request → Type
  Request : Type
  Status : Type
  what the call now finds in the data that it reads (`Pin.isLooseInput`). No reply follows. -/
  | .random => Option U64
  | .tsc => U64
  | act (a : I.Act)
  | error (number : Nat)
  | notice (thread : Nat) (what : I.Notice)
  | ok (a : α)
  | reply (thread : Nat) (q : I.Request) (a : I.Reply q)
  | request (thread : Nat) (q : I.Request)
  | sample (thread : Nat) (x : SampleSource) (v : x.Value)
-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-! The types that an operating system supplies, and the events of a trace. -/
/-- One entry of a trace. Threads are numbered from zero, across processes. -/
/-- What a kernel exchanges with the world, and what its specification leaves open. -/
/-- What RDTSC and RDTSCP read, and what RDRAND and RDSEED draw from. -/
@[expose] public section
abbrev SampleSource.Value : SampleSource → Type
abbrev U64 := Bits 64
end X86.User
inductive Event (I : Interface)
inductive OrError (α : Type)
inductive SampleSource | tsc | random
module
namespace X86.User
public import X86.Base.Address
structure Interface where
