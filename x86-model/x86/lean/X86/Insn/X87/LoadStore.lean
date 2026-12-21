














    (do loadAs .bytewise 16 (← locateMem (a.plus 8) 2 .read))
    beforePush indefinite do computeOne Ieee.exactly (Extended.ofSigned (← readMem .b64 a))
    Sem Unit := do
    storeInTwo (← quirk .tenBytesCheckedFirst) a (x.zext 64) (x.slice 64 16)
    whenShown .stoppedStoreChecked (void (locateMem a (min 8 (n / 8)) .write))
    whenShownIf .stoppedStoreChecked (n == 80) (void (locateMem (a.plus 8) 2 .write))
  else do pure ((← undefinedResult .badDecimal 80) [x.toNat])
  else if n == 80 then do
  else store (← locateMem a (n / 8) .write) x
  if (Extended.digits x).all (· <ᵇ 10) then computeOne Ieee.exactly (Extended.ofDecimal x)
  if (← x87).stopped storeStops then do
  let (low, high) ← loadInTurn .laterFaultFirst (do loadAs .bytewise 64 (← locateMem a 8 .read))
  let x ← readTenBytes a
  pure (Extended.round (← fullPrecision) [] (Ieee.scale Extended.one 1 c.exact)).value
  pure (high ++ low)
  writeNumber a (← (convert (← x87).control (← valueSt st0)).report)
  | .bcd => writeConverted a fun c => Extended.toDecimal c.mode
  | .double => do return Extended.ofFloat Ieee.double (← readMem .b64 a)
  | .extended => do writeNumber a (← copySt st0)
  | .fld1 => .ratio false 1 1
  | .fldl2e => .ratio false Series.unit Series.ln2
  | .fldl2t => .ratio false Series.ln10 Series.ln2
  | .fldlg2 => .ratio false Series.ln2 Series.ln10
  | .fldln2 => .ratio false Series.ln2 Series.unit
  | .fldpi => .ratio false Series.pi Series.unit
  | .fldz => .ratio false 0 1
  | .int16 => do return Extended.ofSigned (← readMem .b16 a)
  | .int32 => do return Extended.ofSigned (← readMem .b32 a)
  | .int64 => writeConverted a fun c => Extended.toSigned 64 c.mode
  | .mem (.short format) a => do computeOne Ieee.exactly (← beforePush .unsupported (format.read a))
  | .mem .bcd a => beforePush indefinite (readDecimal a)
  | .mem .extended a => beforePush indefinite (readTenBytes a)
  | .mem .int64 a =>
  | .mem f a => (embed f).write a
  | .mem format a => format.read a
  | .reg i => beforePush indefinite (copySt i)
  | .reg i => do writeSt i (← copySt st0)
  | .reg i => valueSt i
  | .short .double => writeConverted a (Extended.toFloat Ieee.double)
  | .short .int16 => writeConverted a fun c => Extended.toSigned 16 c.mode
  | .short .int32 => writeConverted a fun c => Extended.toSigned 32 c.mode
  | .short .single => writeConverted a (Extended.toFloat Ieee.single)
  | .single => do return Extended.ofFloat Ieee.single (← readMem .b32 a)
-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-! Moving numbers between memory and the x87 stack. -/
/-- A stopped store may still fault on its address. -/
/-- A ten-byte number is accessed as eight bytes and two, neither promised to be atomic. -/
/-- Rounding a constant reports nothing. SDM 1 8.3.4. -/
/-- The value a load pushes. -/
@[expose] public section
def readDecimal (a : Address) : Sem (Bits 80) := do
def readTenBytes (a : Address) : Sem (Bits 80) := do
def ShortFormat.read (a : Address) : ShortFormat → Sem X87Value
def StMem.loaded : StMem X87Format → Sem (Bits 80)
def StMem.value : StMem ShortFormat → Sem X87Value
def StMem.writeTop {Format : Type} (embed : Format → X87Format) : StMem Format → Sem Unit
def writeConverted {n : Nat} (a : Address) (convert : X87Control → X87Value → Rounded n) :
def writeNumber {n : Nat} (a : Address) (x : Bits n) : Sem Unit := do
def X87Constant.exact : X87Constant → ExactResult
def X87Constant.value (c : X87Constant) : Sem (Bits 80) := do
def X87Format.write (a : Address) : X87Format → Sem Unit
end X86.Insn
module
namespace X86.Insn
open Extended (indefinite)
open Sem
public import X86.Arith.Series
public import X86.Insn.X87.Stack
