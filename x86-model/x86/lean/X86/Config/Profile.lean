
















    .never
  | .always, shown => shown
  | .debugTrapsInexact | .plainTrapsInexact | .systemTrapsInexact | .trapReportFree
  | .invlpgbPassesIssuer | .invlpgbPassesTarget | .invlpgbKeepsCode => .never
  | .longBreakpointFree | .disabledSlotsReported | .trapResumeFlagFree | .exitDropsHeldStep =>
  | .may, _ => true
  | .never, shown => !shown
  | .staleCode | .staleOwnCode | .streamedCodeMissed => .never
  | .startupUnordered | .apicErrorsFree => .never
  | d => p d
  | d => p d
  | d => p d
  | d => p d
-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-! A profile says which choices a machine never, sometimes or always shows. -/
/-- Assumes debug traps are exact, which neither vendor promises. -/
/-- Assumes INVLPGB ends only after buffered stores and drops fetched code on the processors it
/-- Assumes that fetched code is current, but for code read ahead, if no processor starts with
/-- Assumes that INIT and startup signals arrive after older signals and are not dropped on the way,
/-- Every `Choice` may show. Most `Quirk`s follow each processor's vendor, so this is not the union
/-- How often a machine shows a choice where it could. -/
/-- No `Choice` is shown, but as `AccessLog.trapFirst` says. Chips always show a few, so this is no
/-- The `wish`, if the policy admits it, and otherwise its opposite. -/
/-- When a machine shows each choice. Rules that ask `allows` treat `always` as `may`. -/
@[expose] public section
abbrev allows (p : Profile) (d : Choice) : Bool := (p d).admits true
abbrev Profile := Choice → Policy
concerns. AMD promises only part of it. -/
def all : Profile := fun _ => .may
def Le (p q : Profile) : Prop := ∀ d shown, (p d).admits shown → (q d).admits shown
def Policy.admits : Policy → (shown : Bool) → Bool
def Policy.pick (x : Policy) (wish : Bool) : Bool := if x.admits wish then wish else !wish
def strict : Profile := fun _ => .never
def withCurrentCode (p : Profile) : Profile
def withExactTraps (p : Profile) : Profile
def withOrderedShootdowns (p : Profile) : Profile
def withOrderedStartup (p : Profile) : Profile
end Profile
end X86
inductive Policy | never | may | always
message is refused and no APIC address is bad. -/
module
namespace Profile
namespace X86
of the two vendors' machines. -/
prefetched code (docs/MEMORY.md 34, 37, 38). -/
public import X86.Config.Choice
real processor. -/
which neither vendor promises. INIT may still pass a startup signal. On AMD it also assumes that no
