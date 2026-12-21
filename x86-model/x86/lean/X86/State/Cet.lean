










     (11, e.tracker == .waiting)]
     (4, e.noTrackEn), (5, e.suppressDis), (10, e.tracker == .suppressed),
    [(0, e.shStkEn), (1, e.wrShStkEn), (2, e.endbrEn), (3, e.legIwEn),
    legacyMap := x.slice 12 52 }
    noTrackEn := x.bit 4, suppressDis := x.bit 5
    tracker := if x.bit 11 then .waiting else if x.bit 10 then .suppressed else .idle
  (user kernel : CetControl)
  /-- A prefix may exempt a branch. -/
  /-- Calls and returns use the shadow stack. -/
  /-- Entering a legacy page does not suppress tracking. -/
  /-- Indirect branches must land on ENDBR. -/
  /-- Near branches are not tracked until ENDBR or a far transfer. -/
  /-- Pages marked in the legacy map may be entered anywhere. -/
  /-- The address of a table with a shadow stack for each dedicated interrupt stack. -/
  /-- The next instruction must be ENDBR. -/
  /-- The page at which a map with one bit for each page of code starts. -/
  /-- The shadow stack to enter each privilege level with. -/
  /-- WRSS may write the shadow stack. -/
  deriving DecidableEq
  e.legacyMap ++ Bits.ofFlags 12
  endbrEn : Bool
  isstAddr : Bits 64
  legacyMap : Bits 52
  legIwEn : Bool
  noTrackEn : Bool
  plSsp : Table (Bits 2) (Bits 64)
  shStkEn : Bool
  suppressDis : Bool
  tracker : Tracker
  wrShStkEn : Bool
  { c with plSsp := c.plSsp.set level ssp }
  { shStkEn := x.bit 0, wrShStkEn := x.bit 1, endbrEn := x.bit 2, legIwEn := x.bit 3
  | idle
  | suppressed
  | waiting
-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-! Control-flow enforcement (CET). A shadow stack is a protected copy of the return addresses.
@[expose] public section
Branch tracking makes indirect jumps land on an ENDBR instruction. SDM 1 18, APM 2 18. -/
def Cet.initial : Cet := ⟨.ofBits 0#64, .ofBits 0#64, .const 0#64, 0#64⟩
def Cet.save (c : Cet) (level : Bits 2) (ssp : Bits 64) : Cet :=
def CetControl.ofBits (x : Bits 64) : CetControl :=
def CetControl.toBits (e : CetControl) : Bits 64 :=
end X86
inductive Tracker
module
namespace X86
public import X86.Base.Bits
public import X86.Base.Table
structure Cet where
structure CetControl where
