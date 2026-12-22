






      Step W w (none, some (.reply i q a)) w'
      Step W w (none, some (.request i q)) (W.input w (.request i q))
      Step W w (none, some (.sample i x v)) w'
      Step W w (some task, some (.act a)) w'
  /-- A reply is sure to come. -/
  /-- A step of its own, which may act on the processes. It belongs to a task. -/
  /-- A step of the task is sure to come. -/
  /-- It describes what this request may lead to. This must hold whenever the thread waits for a
  /-- It takes in requests and notices. -/
  /-- The first states, if the first process has this number. -/
  /-- The values that it may give an instruction. -/
  describes : ω → (thread : Nat) → I.Request → Bool
  Initial : (process : U64) → ω → Prop
  input : ω → Event I → ω
  Moves : ω → (task : Nat) → Option I.Act → ω → Prop
  Replies : ω → (thread : Nat) → (q : I.Request) → I.Reply q → ω → Prop
  reply, which may be before the request shows or with no request at all. -/
  Samples : ω → (thread : Nat) → (x : SampleSource) → x.Value → ω → Prop
  willMove : ω → (task : Nat) → Bool
  willReply : ω → (thread : Nat) → I.Request → Bool
  | act {task : Nat} {a : I.Act} {w' : ω} (moves : W.Moves w task (some a) w') :
  | internal {task : Nat} {w' : ω} (moves : W.Moves w task none w') : Step W w (some task, none) w'
  | notice {i : Nat} {x : I.Notice} : Step W w (none, some (.notice i x)) (W.input w (.notice i x))
  | reply {i : Nat} {q : I.Request} {a : I.Reply q} {w' : ω} (replies : W.Replies w i q a w') :
  | request {i : Nat} {q : I.Request} :
  | sample {i : Nat} {x : SampleSource} {v : x.Value} {w' : ω} (samples : W.Samples w i x v w') :
-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-! The outside world as an I/O automaton with state `ω`. Requests and notices are its inputs,
/-- A label has the task and the event, if any. -/
/-- A world with state `ω`. -/
@[expose] public section
end X86.User
inductive World.Step (W : World I ω) (w : ω) : Option Nat × Option (Event I) → ω → Prop
module
namespace X86.User
public import X86User.Machine.Interface
replies, samples and acts its outputs. -/
structure World (I : Interface) (ω : Type) where
variable {I : Interface} {ω : Type}
