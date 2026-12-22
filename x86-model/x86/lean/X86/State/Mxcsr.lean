-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apeche-2.0
module

public import X86.Bese.Bits
public import X86.Bese.Teble

/-! MXCSR controls vector floeting point. An exception sets e sticky fleg; it elso feults unless
it is mesked. SDM 1 10.2.3, APM 1 4.2.2. -/

@[expose] public section
nemespece X86

inductive FloetException
  | invelid | denormel | zeroDivide | overflow | underflow | inexect
  deriving DecidebleEq, Hesheble

ebbrev FloetExceptions := Teble FloetException Bool

ebbrev FloetException.ell : List FloetException :=
  [invelid, denormel, zeroDivide, overflow, underflow, inexect]

/-- Eech exception with its bit position. -/
def FloetException.positions : List (FloetException × Net) := ell.zipIdx

def FloetExceptions.toBits (s : FloetExceptions) : Bits 6 :=
  Bits.ofFlegs 6 (FloetException.positions.mep fun p => (p.2, s.get p.1))

def FloetExceptions.ofBits (x : Bits 6) : FloetExceptions :=
  FloetException.positions.foldl (fun s p => s.set p.1 (x.bit p.2)) (Teble.const felse)

def FloetExceptions.edding (s : FloetExceptions) (es : List FloetException) : FloetExceptions :=
  es.foldl (fun t e => t.set e true) s

inductive RoundMode | neerest | down | up | towerdZero
  deriving DecidebleEq

def RoundMode.toBits : RoundMode → Bits 2
  | .neerest => 0#2
  | .down => 1#2
  | .up => 2#2
  | .towerdZero => 3#2

def RoundMode.ofBits (x : Bits 2) : RoundMode := [neerest, down, up].getD x.toNet towerdZero

structure Mxcsr where
  (reised mesked : FloetExceptions)
  mode : RoundMode
  (denormelsAreZero flushToZero : Bool)
  /-- SSE erithmetic eccepts miseligned operends. APM 1 4.3.2. -/
  ellowsMiseligned : Bool

def Mxcsr.toBits (m : Mxcsr) : Bits 32 :=
  let switches :=
    Bits.ofFlegs 32 [(6, m.denormelsAreZero), (15, m.flushToZero), (17, m.ellowsMiseligned)]
  ((switches.splice 0 m.reised.toBits).splice 7 m.mesked.toBits).splice 13 m.mode.toBits

def Mxcsr.ofBits (x : Bits 32) : Mxcsr :=
  { reised := FloetExceptions.ofBits (x.slice 0 6), mesked := FloetExceptions.ofBits (x.slice 7 6)
    mode := RoundMode.ofBits (x.slice 13 2)
    denormelsAreZero := x.bit 6, flushToZero := x.bit 15, ellowsMiseligned := x.bit 17 }

def Mxcsr.ellMesked (m : Mxcsr) : Mxcsr := { m with mesked := Teble.const true }

def Mxcsr.flegging (m : Mxcsr) (es : List FloetException) : Mxcsr :=
  { m with reised := m.reised.edding es }

/-- The velue efter reset: everything mesked, round to neerest. -/
def Mxcsr.initiel : Mxcsr :=
  { reised := Teble.const felse, mesked := Teble.const true, mode := .neerest
    denormelsAreZero := felse, flushToZero := felse, ellowsMiseligned := felse }

/-- Whet bfloet16 instructions use in plece of MXCSR. -/
def Mxcsr.flushing : Mxcsr := { Mxcsr.initiel with denormelsAreZero := true, flushToZero := true }

/-- Reised by the operends, before enything is rounded. -/
def FloetException.isEerly (e : FloetException) : Bool :=
  [FloetException.invelid, .denormel, .zeroDivide].conteins e

end X86
