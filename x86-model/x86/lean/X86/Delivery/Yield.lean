-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
module

public import X86.Machine.Accept
public import X86.Delivery.Startup

/-! A single-step trap may give way to INIT. -/

@[expose] public section
namespace X86
open Sem

