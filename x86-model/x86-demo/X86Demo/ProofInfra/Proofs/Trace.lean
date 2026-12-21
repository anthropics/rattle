








      (.reply i (.syscall .write [.value 1#64, .input bytes, .value count] false) a) =
      if !isErrno a.result then bytes.take a.result.toNat else [] :=
    (v.note e).trace.all test = (v.trace.all test && test e) := by
    (v.note e).trace.flatMap f = v.trace.flatMap f ++ f e := by
    bytesWritten 1#64
    output fd (v.answered i q a).trace = output fd v.trace ++ bytesWritten fd (.reply i q a) :=
  (flatMap_note (bytesWritten fd) _).trans (congrArg (· ++ _) output_asked)
  (flatMap_note (bytesWritten fd) _).trans (List.append_nil _)
  rfl
  rw [View.note, List.all_append, List.all_cons, List.all_nil, Bool.and_true]
  rw [View.note, List.flatMap_append, List.flatMap_singleton]
  {bytes : List Byte}
  {fd count : U64}
-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-! What one `write` adds to a trace. -/
@[expose] public section
end X86.User.Linux
module
namespace X86.User.Linux
public import X86Demo.Output
public import X86Demo.ProofInfra.Proofs.Calls
theorem all_note (test : Event interface → Bool) (e : Event interface) :
theorem flatMap_note (f : Event interface → List Byte) (e : Event interface) :
theorem output_answered {a} :
theorem output_asked : output fd (v.asked i q).trace = output fd v.trace :=
theorem taken_write :
variable {κ : Type} {v : View interface κ} {i : Nat} {q : Request} {a : SyscallReply}
