-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
module

public import X86.State.Translation

/-! The flushes that a hypervisor asks for. SDM 3C 31.4.3.1, APM 2 15.16. INVEPT is
`TlbOp.invept`. -/

@[expose] public section
namespace X86.TlbFlush

def whole (asids : Asids) (globals : Bool) (nested : NestedReach) : TlbFlush :=
  { pages := none, tables := none, pcid := none, globals := globals, widePages := true
    asids := asids, nested := nested }

/-! INVVPID, types 0 to 3. -/

/-- Chips may keep a 4 MiB page, against the manual. -/
def invvpidAddress (vpid : Bits 32) (la : Bits 64) : TlbFlush :=
  { pages := some [la], tables := some [la], pcid := none, globals := true, widePages := false
    asids := .only vpid, nested := .guestTables }

