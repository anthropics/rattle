-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
module

public import X86.State.Interrupt

/-! Kinds of events and named vectors. FRED frames, the VMCS and the VMCB use the same numbers for
the kinds. SDM 3A 8.3.2 and 3C Table 27-18, APM 2 15.20. -/

@[expose] public section
namespace X86

inductive EventKind
  | external | reserved | nmi | hardwareException | softwareInterrupt | privilegedException
  | softwareException | other
  deriving DecidableEq

/-- In the order of their numbers. -/
def EventKind.all : List EventKind :=
  [.external, .reserved, .nmi, .hardwareException, .softwareInterrupt, .privilegedException,
   .softwareException, .other]

def EventKind.number : EventKind → Nat
  | .external => 0
  | .reserved => 1
  | .nmi => 2
  | .hardwareException => 3
  | .softwareInterrupt => 4
  | .privilegedException => 5
  | .softwareException => 6
  | .other => 7

def InjectedKind.eventKind : InjectedKind → EventKind
  | .exception => .hardwareException
  | .int1 => .privilegedException
  | .nmi => .nmi
  | .software => .softwareInterrupt

namespace VectorOf
abbrev debug : Bits 8 := 1#8
abbrev nmi : Bits 8 := 2#8
