


  cases call <;> decide +kernel
-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-! The build fails here if a statement has no proof, the library uses extra axioms, or a system
call has no number of its own. -/
example (call : X86.User.Sysno) : X86.User.Sysno.decode call.number = some call := by
import X86.Proofs.Proved
import X86User
run_cmd X86.checkProved `X86User
