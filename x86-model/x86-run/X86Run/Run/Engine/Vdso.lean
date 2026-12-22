


  if f.size < 2 ^ 20 && v.valid then some v else none
  let entries := vdsoNames.filterMap fun y => (vdsoSymbol f y.1).map (·, y.1)
  let v : Vdso := ⟨.ofNat _ ((f.size + 4095) / 4096 * 4096), f.get, entries, false⟩
-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-! Finding the functions in the image of a vDSO. -/
/-- Whole pages are mapped. -/
def vdsoOf (f : File) : Option Vdso :=
end X86.User.Runner
import X86User.Linux.Host
namespace X86.User.Runner
open Linux
