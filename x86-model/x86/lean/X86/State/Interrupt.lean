



































    match c.index with
    | .gate vector => Bits.zext 64 (vector ++ 2#3)
    | .none => 0#64
    | .segment s => Bits.zext 64 { s with rpl := 0#2 }.toBits
  /-- A refusal by the host's page tables that the guest handles. SDM 3C 28.5.8. -/
  /-- INT n. -/
  /-- INT3 and INTO. -/
  /-- Raised while delivering anything but a `software` interrupt. -/
  /-- SYSCALL and SYSENTER, with FRED. -/
  /-- The kernel has disabled these register components; delivered as #NM. -/
  Bits.ofBool 64 c.external |||
  deriving DecidableEq
  else if [14, 20].contains vector then .pageFault
  else if vector == 8 then .doubleFault else .benign
  errorCode : Option (Bits 32)
  exceptionClass : ExceptionClass
  external : Bool
  if [0, 10, 11, 12, 13, 21, 29, 30].contains vector then .contributory
  index : ErrorIndex
  kind : InjectedKind
  match during, e.exceptionClass with
  vector : Bits 8
  | .alignmentCheck _ => .alignmentCheck external
  | .alignmentCheck _ => 17#8
  | .benign, _ | _, .benign | .contributory, .pageFault => some e
  | .boundRange => 5#8
  | .code hits => { dr6 with hits := others ||| hits }
  | .controlProtection _ => 21#8
  | .debug _ => 1#8
  | .deviceNotAvailable | .xfd _ => 7#8
  | .divideError => 0#8
  | .doubleFault => 8#8
  | .doubleFault, _ => none
  | .endbranch => 3#64
  | .exception e => e.exceptionClass
  | .exception e => e.vector
  | .external vector => r.cr4.uintr && r.efer.lma && vector == r.uintr.uinv
  | .farReturn => 2#64
  | .generalProtection _ => 13#8
  | .generalProtection c => .generalProtection { c with external := external }
  | .generalProtection c => .invalidTss c
  | .generalProtection c => some c.index
  | .injected x => x.exceptionClass
  | .injected x => x.kind == .software
  | .injected x => x.vector
  | .invalidOpcode => 6#8
  | .invalidTss _ => 10#8
  | .invalidTss c => .invalidTss { c with external := external }
  | .invalidTss c | .generalProtection c => .generalProtection { c with index := .none }
  | .memory | .int1 => { dr6 with hits := others }
  | .nearReturn => 1#64
  | .nmi _ => 2#8
  | .nmi _ => true
  | .pageFault _ _ (.nested _) => true
  | .pageFault _ _ _ => 14#8
  | .pageFault address _ _ => { r with cr2 := address }
  | .registerAccess => { dr6 with hits := others, bd := true }
  | .rstorssp => 4#64
  | .segmentNotPresent _ => 11#8
  | .segmentNotPresent c => .segmentNotPresent { c with external := external }
  | .setssbsy => 5#64
  | .simdError => 19#8
  | .singleStep => { dr6 with hits := others, bs := true }
  | .singleStep | .memory | .taskSwitch => true
  | .software _ _ => true
  | .software _ _ | .external _ | .nmi _ => .benign
  | .software _ vector | .external vector => vector
  | .stackFault _ => 12#8
  | .stackFault c => .stackFault { c with external := external }
  | .taskSwitch => { dr6 with hits := others, bt := true }
  | .virtualization => 20#8
  | .x87Error => 16#8
  | .xfd components => { r with xfdErr := components }
  | _ => false
  | _ => false
  | _ => false
  | _ => false
  | _ => false
  | _ => none
  | _ => r
  | _, _ => some .doubleFault
  | alignmentCheck (external : Bool)
  | boundRange
  | code (hits : Bits 4)
  | controlProtection (cause : ControlFault)
  | debug (cause : DebugCause)
  | deviceNotAvailable
  | divideError
  | doubleFault
  | e => e
  | e => e
  | e => e
  | exception (e : Exception)
  | external (vector : Bits 8)
  | gate (vector : Bits 8)
  | generalProtection (code : ErrorCode)
  | injected (x : Injected)
  | interrupt
  | invalidOpcode
  | invalidTss (code : ErrorCode)
  | nmi (sources : Bits 16)
  | none
  | pageFault (address : Bits 64) (access : Access) (cause : PageFaultCause)
  | segment (s : Selector)
  | segmentNotPresent (code : ErrorCode)
  | simdError
  | singleStep | memory | registerAccess | taskSwitch | int1
  | software (kind : SoftwareKind) (vector : Bits 8)
  | stackFault (code : ErrorCode)
  | systemCall
  | trap
  | virtualization
  | x87Error
  | xfd (components : Bits 64)
-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-! ## Exceptions -/
/-! ## Interrupts -/
/-! ## What an exception reports -/
/-! An interrupt transfers control to a handler chosen by its vector. Exceptions are raised by the
/-- `int1` is what Intel calls a privileged software exception. -/
/-- `memory` is a data or port breakpoint, or a bus lock. -/
/-- An event that a host gives its guest. It changes no other register. -/
/-- An invalid-task or protection fault, as a protection fault that has no index. -/
/-- SDM 3A Table 7-4, APM 2 Table 8-2. -/
/-- The fault for a segment that a task-state segment names. -/
/-- Two faults leave their cause in a register. -/
/-- What a control-protection fault reports. -/
/-- What a protection fault reports. SDM 3A 7.13, APM 2 8.4.1. -/
/-- What to deliver when `e` is raised during a delivery of the given class; `none` shuts the
@[expose] public section
def ControlFault.toBits : ControlFault → Bits 64
def DebugCause.isTrap : DebugCause → Bool
def DebugCause.record (dr6 : Dr6) (others : Bits 4) : DebugCause → Dr6
def ErrorCode.toBits (c : ErrorCode) : Bits 64 :=
def ErrorCode.zero : ErrorCode := ⟨.none, false⟩
def Exception.escalate (e : Exception) (during : ExceptionClass) : Option Exception :=
def Exception.exceptionClass (e : Exception) : ExceptionClass := .ofVector e.vector.toNat
def Exception.inTask : Exception → Exception
def Exception.isNestedPageFault : Exception → Bool
def Exception.protectionIndex : Exception → Option ErrorIndex
def Exception.report (r : Regs) : Exception → Regs
def Exception.vector : Exception → Bits 8
def Exception.withExternal (external : Bool) : Exception → Exception
def Exception.withoutIndex : Exception → Exception
def ExceptionClass.ofVector (vector : Nat) : ExceptionClass :=
def Interrupt.exceptionClass : Interrupt → ExceptionClass
def Interrupt.isNmi : Interrupt → Bool
def Interrupt.isSoftware : Interrupt → Bool
def Interrupt.vector : Interrupt → Bits 8
def Regs.notifiedBy (r : Regs) : Interrupt → Bool
end X86
inductive ControlFault | nearReturn | farReturn | endbranch | rstorssp | setssbsy
inductive DebugCause
inductive ErrorIndex
inductive Exception
inductive InjectedKind | exception | int1 | nmi | software
inductive Interrupt
inductive SoftwareKind
module
namespace X86
processor down. SDM 3A 7.15 (vector 8), APM 2 8.2.9. -/
public import X86.State.Regs
public import X86.State.Translation
running instruction; the others come from INT n, INT3, INTO, a system call under FRED, or outside.
SDM 3A 7.15, APM 2 8.2. -/
structure ErrorCode where
structure Injected where
