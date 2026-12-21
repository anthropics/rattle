-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
module

public import X86.Chip.Covered
public import X86.Chip.Estimates
public import X86.Chip.Standing
public import X86.Insn.Xsave.Fit
public import X86.Chip.VmxValid
public import X86.Model
public import X86.Virt.Vmx.Start

/-! The claim of the model about real systems, which is tested, not proved.

**Given.** Take a system, bare or virtual, a `Config.Valid` `cfg` whose fields other than the
profile are true of it, and a state `s` of it.
- Every processor is between instructions. None is delivering an event, owes a debug trap, or is in
  the delay after STI or a load of SS.
- None is in a transaction or elided lock, an enclave, a trust domain's monitor or system management
  mode.
- No load that first shows later, in a result, a flag, a fault or the lack of one, has read bytes
  that have since changed.
- `s` holds the registers, hidden ones included, each `Status`, the interrupt controllers, clocks,
  platform registers and memory.
- `s` holds what is still pending: buffered stores, interrupt messages, shootdowns, walks that are
  cached, failed or under way, and code and data read early.

**Then** some run of `x86 cfg` from `s` matches the system.
- It has each processor's registers and status after each instruction or delivery, but for values
  that A38 of docs/CLAIM.md excuses.
- It completes the same instructions, in order, with the same bytes.
- These two leave out rounds of a repeated instruction, restarts, what an elided lock undoes, system
  management mode and a hypervisor outside the system.
- It has exactly the processors' port accesses and ends of level-triggered interrupts, and the
  interrupts and RAM accesses of devices (A35 and A37 leave some out), in an order that respects
  when they happened. A device's store happens when processors can see it, and lands in the next
  step. An interrupt ends in the write to EOI, and devices may see that later.
- The clocks follow the system's counters, a little behind or ahead where RDTSC runs out of order.
- Whenever every processor's `Status` is `stopped` and all the system's stores have landed, it has
  empty buffers and the same RAM.

**Until.** This holds until a processor is stuck or an assumption in docs/CLAIM.md or docs/GUESTS.md
first fails from `s` on. After that nothing is claimed for any processor. Nor is the run claimed to
be `Fair`.

**Virtual machines.** docs/CLAIM.md says under Statement how `s` takes `Virt`, and when a start or a
VMX instruction counts as stuck.

**What a system does not show.** Some of `s` records history, such as `xrstorInfo`, or an outcome
that the model settles before a chip does, such as the pieces of a buffered store. The claim is only
that some values make it true, so a proof must cover all. docs/CLAIM.md lists these under Start.

**Empty caches.** docs/CLAIM.md says under Statement when the claim also holds with a processor's
caches and buffer empty.

**Stuck user code.** docs/CLAIM.md gives under Statement the one exception to Until. It is not
tested.

**Profiles.** The profile may be the least (`Config.Exact`). A result that it frees need not match
`CpuModel.result`. `Evidence` says what the claim rests on, and any family it names is the true one;
`withCurrentCode`, `withExactTraps`, `withOrderedShootdowns` and `withOrderedStartup` assume
more. -/

@[expose] public section
namespace X86
