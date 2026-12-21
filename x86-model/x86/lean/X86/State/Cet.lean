-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
module

public import X86.Base.Bits
public import X86.Base.Table

/-! Control-flow enforcement (CET). A shadow stack is a protected copy of the return addresses.
Branch tracking makes indirect jumps land on an ENDBR instruction. SDM 1 18, APM 2 18. -/

@[expose] public section
namespace X86

inductive Tracker
  | idle
  /-- The next instruction must be ENDBR. -/
  | waiting
  /-- Near branches are not tracked until ENDBR or a far transfer. -/
  | suppressed
  deriving DecidableEq

structure CetControl where
  /-- Calls and returns use the shadow stack. -/
  shStkEn : Bool
  /-- WRSS may write the shadow stack. -/
  wrShStkEn : Bool
  /-- Indirect branches must land on ENDBR. -/
  endbrEn : Bool
  /-- Pages marked in the legacy map may be entered anywhere. -/
  legIwEn : Bool
  /-- A prefix may exempt a branch. -/
  noTrackEn : Bool
