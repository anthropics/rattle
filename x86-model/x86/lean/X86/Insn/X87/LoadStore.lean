-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
module

public import X86.Arith.Series
public import X86.Insn.X87.Stack

/-! Moving numbers between memory and the x87 stack. -/

@[expose] public section
namespace X86.Insn
open Sem
open Extended (indefinite)

/-- A ten-byte number is accessed as eight bytes and two, neither promised to be atomic. -/
def readTenBytes (a : Address) : Sem (Bits 80) := do
  let (low, high) ← loadInTurn .laterFaultFirst (do loadAs .bytewise 64 (← locateMem a 8 .read))
    (do loadAs .bytewise 16 (← locateMem (a.plus 8) 2 .read))
  pure (high ++ low)

/-- A stopped store may still fault on its address. -/
def writeNumber {n : Nat} (a : Address) (x : Bits n) : Sem Unit := do
  if (← x87).stopped storeStops then do
    whenShown .stoppedStoreChecked (void (locateMem a (min 8 (n / 8)) .write))
    whenShownIf .stoppedStoreChecked (n == 80) (void (locateMem (a.plus 8) 2 .write))
  else if n == 80 then do
    storeInTwo (← quirk .tenBytesCheckedFirst) a (x.zext 64) (x.slice 64 16)
  else store (← locateMem a (n / 8) .write) x

def ShortFormat.read (a : Address) : ShortFormat → Sem X87Value
  | .single => do return Extended.ofFloat Ieee.single (← readMem .b32 a)
  | .double => do return Extended.ofFloat Ieee.double (← readMem .b64 a)
  | .int16 => do return Extended.ofSigned (← readMem .b16 a)
  | .int32 => do return Extended.ofSigned (← readMem .b32 a)

def StMem.value : StMem ShortFormat → Sem X87Value
  | .reg i => valueSt i
  | .mem format a => format.read a

def readDecimal (a : Address) : Sem (Bits 80) := do
  let x ← readTenBytes a
  if (Extended.digits x).all (· <ᵇ 10) then computeOne Ieee.exactly (Extended.ofDecimal x)
