-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
module

public import X86.Base.Bits

/-! Pure functions on lanes and bits. -/

@[expose] public section
namespace X86.Insn

variable {n w : Nat}

def setLanes (x : Bits n) (lanes : List (Nat × Bits w)) : Bits n :=
  lanes.foldl (fun y l => y.splice (w * l.1) l.2) x

/-- An index counts lanes modulo their number. -/
def laneAt (w i : Nat) (x : Bits n) : Bits w := x.slice (w * i % n) w

def setLaneAt (i : Nat) (x : Bits n) (y : Bits w) : Bits n := x.splice (w * i % n) y

def mapLanes (w : Nat) (f : Bits w → Bits w) (x : Bits n) : Bits n :=
  Bits.ofLanes n w fun i => f (x.lane w i)

def zipLanes (w : Nat) (f : Bits w → Bits w → Bits w) (x y : Bits n) : Bits n :=
