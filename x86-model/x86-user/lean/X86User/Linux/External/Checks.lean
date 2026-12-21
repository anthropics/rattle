-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
module

public import X86User.Abi.ElfNumbers
public import X86User.Abi.Signal
public import X86User.Linux.External.Signature

/-! Checks that several rows share, or that need more than a word. -/

@[expose] public section
namespace X86.User.Linux
namespace Checks
open Check Param Extent

/-- The row covers any value without these bits. -/
def flagsBut (mask : Nat) : Param := flags (2 ^ 32 - 1 - mask)

/-- The word at `offset` counts parts of a second. -/
def fraction (offset parts : Nat) : Check := part offset 8 (range 0 (parts - 1))

def twice (check : Check) : Check := both check (part 16 16 check)

def outTime (parts : Nat) : Param := outChecked 16 (fraction 8 parts)

def timespec : Check := both (range 0 LONG_MAX) (fraction 8 (10 ^ 9))

/-- Linux does not read it again when it goes on after a stop. -/
