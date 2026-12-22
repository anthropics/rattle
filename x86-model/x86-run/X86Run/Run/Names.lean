







  if call = .open_ then "open" else ((reprStr call).splitOn ".").getLast!
  text.toNat?.filter fun k => 0 < k && k ≤ limit
  | .instruction => "this instruction"
  | .memory => "the kind of memory that this instruction uses"
  | .staleCode => "code that changed after it was fetched"
  | .system | .controlBlock => "the system state that this instruction uses"
-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-! Words for messages and options. -/
/-- A number from 1 to `limit`. -/
def Sysno.name (call : Sysno) : String :=
def Unmodelled.words : Unmodelled → String
def upTo (limit : Nat) (text : String) : Option Nat :=
def User.Runner.hex (v : Nat) : String := "0x" ++ String.ofList (Nat.toDigits 16 v)
deriving instance Repr for Sysno
end User
end X86
import X86.Machine.Prog
import X86User.Abi.Sysno
namespace User
namespace X86
