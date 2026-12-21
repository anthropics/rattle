-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
module

public import X86.Machine.Guest.GuestNotice
public import X86.State.Apic
public import X86.State.Regs
public import X86.Base.Size
public import X86.Machine.Memory
public import X86.State.Translation

/-! The effect signature of instructions: the operations and the type each one returns. `add [x], 1`
asks at least `translate`, `load`, `store`; with LOCK, `translate`, `rmw`. -/

@[expose] public section
namespace X86

structure Port where
  number : Bits 16
  width : Size32Down

abbrev Port.Value (port : Port) := Bits port.width.size.bits

/-- Requests that the platform answers. -/
inductive PlatformReq
  /-- Ask every processor to drop translations. -/
  | invlpgb (f : TlbFlush)
  /-- Whether a shootdown that this processor asked for is still pending. -/
  | tlbsync
  | readMsr (index : Bits 32)
  | writeMsr (index : Bits 32) (v : Bits 64)
  /-- Interrupt other processors. -/
  | ipi (m : ApicMessage)
  /-- Tell devices that a level-triggered interrupt has ended. -/
  | eoi (vector : Bits 8)
  | portIn (port : Port)
  | portOut (port : Port) (v : port.Value)
  /-- Draw from the random number generator. -/
  | random
  | clock

/-- `readMsr` answers `none` when the platform holds no value; `random` answers `none` when no
number is ready. -/
abbrev PlatformReq.Ans : PlatformReq → Type
  | .invlpgb _ | .writeMsr _ _ | .ipi _ | .eoi _ | .portOut _ _ => Unit
  | .tlbsync => Bool
  | .readMsr _ | .random => Option (Bits 64)
  | .portIn port => port.Value
  | .clock => Nat

/-- Requests for virtual machines that write nothing. -/
inductive VirtReq
  /-- Asked only by guests, which may exit here instead. -/
