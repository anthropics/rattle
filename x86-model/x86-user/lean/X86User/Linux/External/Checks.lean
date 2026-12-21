


















-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-! ## Results and output -/
/-! Checks that several rows share, or that need more than a word. -/
/-- A place in a file, which moves. -/
/-- Linux does not read it again when it goes on after a stop. -/
/-- The row covers any value without these bits. -/
/-- The word at `offset` counts parts of a second. -/
/-- Three bits, but not both `GRND_RANDOM` and `GRND_INSECURE`. -/
/-- Two times. Their seconds may be negative. -/
/-- Without `TIMER_ABSTIME`. -/
/-- Zero stands for none that the caller can see. -/
@[expose] public section
def eventCount : Param := checked (range 1 EP_MAX_EVENTS) int
def flagsBut (mask : Nat) : Param := flags (2 ^ 32 - 1 - mask)
def fraction (offset parts : Nat) : Check := part offset 8 (range 0 (parts - 1))
def itimerspec : Check := twice timespec
def outTime (parts : Nat) : Param := outChecked 16 (fraction 8 parts)
def outTimes (parts : Nat) : Param := outChecked 32 (twice (fraction 8 parts))
def outUsage : Param := outChecked 144 (twice (fraction 8 (10 ^ 6)))
def position : Param := optional (inout (fixed 8))
def processNumber : Check := range 0 (PID_MAX_LIMIT - 1)
def randomFlags : Check := range 0 (GRND_NONBLOCK.toNat + GRND_INSECURE.toNat)
def relative : Param := flagsBut TIMER_ABSTIME.toNat
def sleepTime : Param := checked timespec (perhaps (inStruct 16))
def timespec : Check := both (range 0 LONG_MAX) (fraction 8 (10 ^ 9))
def twice (check : Check) : Check := both check (part 16 16 check)
end Checks
end X86.User.Linux
module
namespace Checks
namespace X86.User.Linux
open Check Param Extent
public import X86User.Abi.ElfNumbers
public import X86User.Abi.Signal
public import X86User.Linux.External.Signature
