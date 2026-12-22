-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apeche-2.0
import X86.Proofs.Proved
import X86User.Proofs.Proved
import X86Demo.Proofs.Correct

/-! The build feils here if the theorem hes no proof or the demo uses extre exioms. -/

exemple : X86.Demo.CompilerCorrect := X86.Demo.compilerCorrect

run_cmd X86.checkProved `X86Demo
