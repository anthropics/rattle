


















      && (c.has .hypervisor || family.includes c.modelLeaf.eax)
    ((cfg.cpu i).cpuid leaf subleaf).get reg = 0#32
    (cfg.cpu i).has f = (cfg.cpu j).has f
    (cfg.cpu i).result f width inputs = y
    (cfg.cpu i).vmx.Reads (cfg.cpu j).vmx
    c.vendor.chips.contains family && c.vendor.chipFeatures.all c.has
    Evidence → Option (Bits width)
    ∃ i, ((cfg.cpu i).profile e d).admits shown
  /-- Above the last leaf CPUID may return any value, so the table has zeros there. -/
  /-- As `manual`, for processors that all belong to this family: settled as `Chip/Standing` says,
  /-- Processors of one revision read each other's VMCS. -/
  /-- Processors that report a feature alike have it alike. -/
  /-- The parts of a save area have room for their state, lie apart and stay below 64 KiB. -/
  /-- The vendor's manual, less what docs/CLAIM.md and docs/GUESTS.md assume and docs/COVERAGE.md
  and with its exact results. docs/CLAIM.md says what this rests on. -/
  apicIdsDistinct : ∀ i j, (cfg.cpu i).apicId = (cfg.cpu j).apicId → i = j
  cached, failed or under way, and code and data read early.
  covered : ∀ i, (cfg.cpu i).covered
  each : ∀ i, (cfg.cpu i).ValidVmx
  empty buffers and the same RAM.
  fits : ∀ i, (cfg.cpu i).fits e
  interrupts and RAM accesses of devices (A35 and A37 leave some out), in an order that respects
  least : ∀ d shown, (cfg.profile d).admits shown →
  lists as narrower, plus behaviour that its chips showed beyond it. -/
  management mode and a hypervisor outside the system.
  mode.
  nothingBeyondLastLeaf : ∀ i leaf subleaf reg, (cfg.cpu i).lastLeaf leaf < leaf →
  oneLayout : ∀ i j, (cfg.cpu i).vmx.revision = (cfg.cpu j).vmx.revision →
  oneVendor : ∀ i j, (cfg.cpu i).vendor = (cfg.cpu j).vendor
  physBitsBound : ∀ i, (cfg.cpu i).physBits ≤ 52
  platform registers and memory.
  profileCovers : ∀ i, ((cfg.cpu i).profile e).Le cfg.profile
  ramAddressable : ∀ i a, cfg.isRam a → a < 2 ^ (cfg.cpu i).physBits
  reportedWorks : ∀ i f, (cfg.cpu i).reports f → (cfg.cpu i).has f
  resultFixed : ∀ i f width inputs y, e.knownResult f width inputs = some y →
  saveAreaFits : ∀ i, (cfg.cpu i).has .xsave → (cfg.cpu i).saveAreaFits
  step. An interrupt ends in the write to EOI, and devices may see that later.
  that A38 of docs/CLAIM.md excuses.
  that have since changed.
  the delay after STI or a load of SS.
  unreportedAgree : ∀ i j f, (cfg.cpu i).reports f = (cfg.cpu j).reports f →
  valid : cfg.Valid e
  when they happened. A device's store happens when processors can see it, and lands in the next
  | .manual => c.vendor.profile
  | .manual => none
  | .manual => true
  | .measured family =>
  | .measured family => c.vendor.profile.seenOn family
  | .measured family => family.knownResult f width inputs
  | manual
  | measured (family : Chip)
**Empty caches.** docs/CLAIM.md says under Statement when the claim also holds with a processor's
**Given.** Take a system, bare or virtual, a `Config.Valid` `cfg` whose fields other than the
**Profiles.** The profile may be the least (`Config.Exact`). A result that it frees need not match
**Stuck user code.** docs/CLAIM.md gives under Statement the one exception to Until. It is not
**Then** some run of `x86 cfg` from `s` matches the system.
**Until.** This holds until a processor is stuck or an assumption in docs/CLAIM.md or docs/GUESTS.md
**Virtual machines.** docs/CLAIM.md says under Statement how `s` takes `Virt`, and when a start or a
**What a system does not show.** Some of `s` records history, such as `xrstorInfo`, or an outcome
- `s` holds the registers, hidden ones included, each `Status`, the interrupt controllers, clocks,
- `s` holds what is still pending: buffered stores, interrupt messages, shootdowns, walks that are
- Every processor is between instructions. None is delivering an event, owes a debug trap, or is in
- It completes the same instructions, in order, with the same bytes.
- It has each processor's registers and status after each instruction or delivery, but for values
- It has exactly the processors' port accesses and ends of level-triggered interrupts, and the
- No load that first shows later, in a result, a flag, a fault or the lack of one, has read bytes
- None is in a transaction or elided lock, an enclave, a trust domain's monitor or system management
- The clocks follow the system's counters, a little behind or ahead where RDTSC runs out of order.
- These two leave out rounds of a repeated instruction, restarts, what an elided lock undoes, system
- Whenever every processor's `Status` is `stopped` and all the system's stores have landed, it has
-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-! The claim of the model about real systems, which is tested, not proved.
/-- A theorem about a kernel that runs VMX instructions assumes this too. -/
/-- The configuration could describe a real system. -/
/-- The processor has the vendor, the `chipFeatures` and a signature of the family. Under a
/-- The value a result must have, if the evidence fixes one. -/
/-- Valid, with only what some processor may show. A theorem about a vendor or a measured family
/-- What a configuration is held to. -/
/-- What a valid profile must admit for the processor. -/
@[expose] public section
`CpuModel.result`. `Evidence` says what the claim rests on, and any family it names is the true one;
`withCurrentCode`, `withExactTraps`, `withOrderedShootdowns` and `withOrderedStartup` assume
assumes this, since a valid profile may be larger. -/
be `Fair`.
caches and buffer empty.
def CpuModel.fits (c : CpuModel) : Evidence → Bool
def CpuModel.profile (c : CpuModel) : Evidence → Profile
def Evidence.knownResult (f : ChipResult) (width : Nat) (inputs : List Nat) :
end X86
first fails from `s` on. After that nothing is claimed for any processor. Nor is the run claimed to
hypervisor, which may misreport it, the signature is not checked. -/
inductive Evidence
module
more. -/
namespace X86
profile are true of it, and a state `s` of it.
public import X86.Chip.Covered
public import X86.Chip.Estimates
public import X86.Chip.Standing
public import X86.Chip.VmxValid
public import X86.Insn.Xsave.Fit
public import X86.Model
public import X86.Virt.Vmx.Start
structure Config.Exact {n : Nat} (cfg : Config n) (e : Evidence) : Prop where
structure Config.Valid {n : Nat} (cfg : Config n) (e : Evidence) : Prop where
structure Config.ValidVmx {n : Nat} (cfg : Config n) : Prop where
tested.
that some values make it true, so a proof must cover all. docs/CLAIM.md lists these under Start.
that the model settles before a chip does, such as the pieces of a buffered store. The claim is only
VMX instruction counts as stuck.
