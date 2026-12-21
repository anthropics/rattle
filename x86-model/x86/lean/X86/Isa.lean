-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
module

public import X86.Cycle
public import X86.Machine.Processor
public import X86.Delivery.Startup
public import X86.Delivery.UserDelivery
public import X86.Delivery.Yield
public import X86.Virt.Cycle

/-! The x86 instruction set: what a processor does at each entry point. The type `Isa` is in
`Machine/Processor`. -/

@[expose] public section
namespace X86
open Sem

def EntryPoint.run (cycle : Sem Unit) : EntryPoint → Sem Unit
  | .instruction => cycle
  | .exception e => do
    yieldToInit e
    Delivery.afterRaise e
