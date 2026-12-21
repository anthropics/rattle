-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
module

public import X86User.Machine.KernelProg

/-! Single requests, for any kernel. -/

@[expose] public section
namespace X86.User
variable {I : Interface} {κ : Type}

def request (q : KernelReq I κ) : KernelProg I κ q.Ans := .ask q .ret
