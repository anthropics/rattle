












    asids := .only asid, nested := nested }
    asids := .only vpid, nested := .guestTables }
    asids := asids, nested := nested }
  whole (.only asid) (globals := false) .guestTables
  whole (.only vpid) (globals := false) .guestTables
  { pages := none, tables := none, pcid := none, globals := globals, widePages := true
  { pages := some [la], tables := some [la], pcid := none, globals := true, widePages := false
  { pages := some [la], tables := some [la], pcid := none, globals := true, widePages := true
-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-! INVLPGA. -/
/-! INVVPID, types 0 to 3. -/
/-! The flushes that a hypervisor asks for. SDM 3C 31.4.3.1, APM 2 15.16. INVEPT is
/-! TLB control 01h, 03h and 07h. -/
/-- Chips may keep a 4 MiB page, against the manual. -/
/-- Entry and exit without VPIDs. -/
@[expose] public section
`TlbOp.invept`. -/
def allAsids : TlbFlush := whole .all (globals := true) .bothTables
def asidKeepGlobals (asid : Bits 32) : TlbFlush :=
def invlpga (asid : Bits 32) (la : Bits 64) (nested : NestedReach) : TlbFlush :=
def invvpidAddress (vpid : Bits 32) (la : Bits 64) : TlbFlush :=
def invvpidAll : TlbFlush := whole .allButZero (globals := true) .guestTables
def invvpidContext (vpid : Bits 32) : TlbFlush := whole (.only vpid) (globals := true) .guestTables
def invvpidKeepGlobals (vpid : Bits 32) : TlbFlush :=
def oneAsid (asid : Bits 32) : TlbFlush := whole (.only asid) (globals := true) .bothTables
def whole (asids : Asids) (globals : Bool) (nested : NestedReach) : TlbFlush :=
def withoutVpids : TlbFlush := invvpidContext 0#32
end X86.TlbFlush
module
namespace X86.TlbFlush
public import X86.State.Translation
