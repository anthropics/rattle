











  (`EarlyRead.claimControl`). -/
  /-- An atomic read-modify-write. Answers the old value. -/
  /-- Any number up to `bound`. -/
  /-- Ask every processor to drop translations. -/
  /-- Asked only by guests, which may exit here instead. -/
  /-- Change the registers that a fault restores. -/
  /-- Draw from the random number generator. -/
  /-- Interrupt other processors. -/
  /-- Tell devices that a level-triggered interrupt has ended. -/
  /-- The code at `loc`, in that order, read at once. `none` if it fails on an outdated copy. -/
  /-- The pages logged as dirty since the entry. -/
  /-- Translate a guest-physical address. -/
  /-- Whether a physical address is ordinary memory. Bytes read ahead there may then be loaded
  /-- Whether a shootdown that this processor asked for is still pending. -/
  /-- Whether any translation is cached under a guest's ASID. -/
  /-- Whether to behave as `d` describes. The profile says which answers it admits. -/
  /-- Whether translations made in another paging mode are cached for this guest. -/
  number : Bits 16
  width : Size32Down
  | .any _ => Nat
  | .choice _ => Bool
  | .clock => Nat
  | .fetch _ => Option (List Byte)
  | .invlpgb _ | .writeMsr _ _ | .ipi _ | .eoi _ | .portOut _ _ => Unit
  | .isRam _ | .unflushed | .caches _ => Bool
  | .load loc | .rmw _ loc _ => loc.Value
  | .logged => List PAddr
  | .notify _ => Unit
  | .platform q => q.Ans
  | .portIn port => port.Value
  | .readApic => Apic
  | .readMsr _ | .random => Option (Bits 64)
  | .store _ _ | .fence _ | .persist _ | .changeTlb _ | .writeApic _ => Unit
  | .tlbsync => Bool
  | .translate _ _ | .translatePhysical _ _ => Translation
  | .virt q => q.Ans
  | any (bound : Nat)
  | caches (asid : Bits 32)
  | changeTlb (v : TlbOp)
  | choice (d : Choice)
  | clock
  | eoi (vector : Bits 8)
  | fence (f : Fence)
  | fetch (loc : Loc)
  | invlpgb (f : TlbFlush)
  | ipi (m : ApicMessage)
  | isRam (a : PAddr)
  | load (loc : Loc)
  | logged
  | notify (x : GuestNotice)
  | persist (f : Regs → Regs)
  | platform (q : PlatformReq)
  | portIn (port : Port)
  | portOut (port : Port) (v : port.Value)
  | random
  | readApic
  | readMsr (index : Bits 32)
  | rmw (who : RmwKind) (loc : Loc) (f : loc.Value → loc.Value)
  | store (kind : StoreKind) (bytes : Bytes)
  | tlbsync
  | translate (la : Bits 64) (acc : Access)
  | translatePhysical (a : PAddr) (kind : AccessKind)
  | unflushed
  | virt (q : VirtReq)
  | writeApic (f : Apic → Apic)
  | writeMsr (index : Bits 32) (v : Bits 64)
-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-! The effect signature of instructions: the operations and the type each one returns. `add [x], 1`
/-- `readMsr` answers `none` when the platform holds no value; `random` answers `none` when no
/-- Requests for virtual machines that write nothing. -/
/-- Requests that the platform answers. -/
/-- The type of the answer to each request. -/
/-- What an instruction may ask of the rest of the machine. Each request is one step. -/
@[expose] public section
abbrev PlatformReq.Ans : PlatformReq → Type
abbrev Port.Value (port : Port) := Bits port.width.size.bits
abbrev Req.Ans : Req → Type
abbrev VirtReq.Ans : VirtReq → Type
asks at least `translate`, `load`, `store`; with LOCK, `translate`, `rmw`. -/
end X86
inductive PlatformReq
inductive Req
inductive VirtReq
module
namespace X86
number is ready. -/
public import X86.Base.Size
public import X86.Machine.Guest.GuestNotice
public import X86.Machine.Memory
public import X86.State.Apic
public import X86.State.Regs
public import X86.State.Translation
structure Port where
