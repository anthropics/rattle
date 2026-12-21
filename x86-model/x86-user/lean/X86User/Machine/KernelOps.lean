








  if fits a then some x else none
-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-! Single requests, for any kernel. -/
/-- `x`, if `a` fits. -/
/-- The result is the old state. -/
@[expose] public section
def admitIf {α : Type} (fits : α → Bool) (a : α) (x : κ) : Option κ :=
def get : KernelProg I κ κ := getModifyState fun x => x
def getModifyState (f : κ → κ) : KernelProg I κ κ := request (.getModify f)
def request (q : KernelReq I κ) : KernelProg I κ q.Ans := .ask q .ret
def store (a : U64) (bytes : List Byte) : KernelProg I κ Unit := request (.store a bytes)
end X86.User
module
namespace X86.User
public import X86User.Machine.KernelProg
variable {I : Interface} {κ : Type}
