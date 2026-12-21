-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
module

public import X86.Virt.ControlMemory

/-! A guest's interrupt controller as a page of memory that the processor keeps up to date.
SDM 3C 32, APM 2 15.29. -/

@[expose] public section
namespace X86
open Sem

/-- The address of the page. Registers have 32 bits and lie 16 bytes apart. -/
abbrev VirtualApic := PAddr

namespace VirtualApic
open Virt
variable (p : VirtualApic)

def apicId : Nat := 0x20
def version : Nat := 0x30
def tpr : Nat := 0x80
def apr : Nat := 0x90
def ppr : Nat := 0xA0
def eoi : Nat := 0xB0
def remoteRead : Nat := 0xC0
def ldr : Nat := 0xD0
def dfr : Nat := 0xE0
def svr : Nat := 0xF0
def isr : Nat := 0x100
def tmr : Nat := 0x180
def irr : Nat := 0x200
def esr : Nat := 0x280
def icrLow : Nat := 0x300
def icrHigh : Nat := 0x310
def timer : Nat := 0x320
def currentCount : Nat := 0x390
def divider : Nat := 0x3E0
def selfIpi : Nat := 0x3F0
def extended : Nat := 0x400
def extendedLvt : Nat := 0x500
