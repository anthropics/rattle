















   .softwareException, .other]
  [.external, .reserved, .nmi, .hardwareException, .softwareInterrupt, .privilegedException,
  [EventKind.softwareInterrupt, .privilegedException, .softwareException, .other].contains e.kind
  deriving DecidableEq
  | .exception (.debug .int1) => .privilegedException
  | .exception => .hardwareException
  | .exception _ => .hardwareException
  | .external => 0
  | .external _ => .external
  | .hardwareException => 3
  | .injected x => x.kind.eventKind
  | .int1 => .privilegedException
  | .nmi => .nmi
  | .nmi => 2
  | .nmi _ => .nmi
  | .other => 7
  | .privilegedException => 5
  | .reserved => 1
  | .software .interrupt _ => .softwareInterrupt
  | .software .systemCall _ => .other
  | .software .trap _ => .softwareException
  | .software => .softwareInterrupt
  | .softwareException => 6
  | .softwareInterrupt => 4
  | external | reserved | nmi | hardwareException | softwareInterrupt | privilegedException
  | softwareException | other
-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-! Kinds of events and named vectors. FRED frames, the VMCS and the VMCB use the same numbers for
/-- An instruction asked for `e`. Unlike `isSoftware`, this includes INT1. -/
/-- In the order of their numbers. -/
/-- The code of a fault during the delivery. -/
/-- Whether a fault during the delivery of `e` sets the external bit of its error code. -/
@[expose] public section
abbrev breakpoint : Bits 8 := 3#8
abbrev debug : Bits 8 := 1#8
abbrev faultCode (e : Interrupt) (index : ErrorIndex) : ErrorCode := ⟨index, e.setsExt⟩
abbrev int1 : Interrupt := .exception (.debug .int1)
abbrev int3 : Interrupt := .software .trap VectorOf.breakpoint
abbrev into : Interrupt := .software .trap VectorOf.overflow
abbrev invalidTss : Bits 8 := 10#8
abbrev isDoubleFault (e : Interrupt) : Bool := e.exceptionClass == .doubleFault
abbrev machineCheck : Bits 8 := 18#8
abbrev nmi : Bits 8 := 2#8
abbrev overflow : Bits 8 := 4#8
abbrev pageFault : Bits 8 := 14#8
abbrev setsExt (e : Interrupt) : Bool := !e.isSoftware
abbrev syscall : Interrupt := .software .systemCall 1#8
abbrev sysenter : Interrupt := .software .systemCall 2#8
abbrev vmmCommunication : Bits 8 := 29#8
abbrev x87Error : Bits 8 := 16#8
def byInstruction (e : Interrupt) : Bool :=
def EventKind.all : List EventKind :=
def EventKind.number : EventKind → Nat
def InjectedKind.eventKind : InjectedKind → EventKind
def kind : Interrupt → EventKind
end Interrupt
end VectorOf
end X86
inductive EventKind
module
namespace Interrupt
namespace VectorOf
namespace X86
public import X86.State.Interrupt
the kinds. SDM 3A 8.3.2 and 3C Table 27-18, APM 2 15.20. -/
