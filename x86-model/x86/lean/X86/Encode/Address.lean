
















      (max how.least (flag (low == 5))) how.dispUnit 32 disp
      displaced rm [] (max how.least (flag (rm == 6))) how.dispUnit 16 disp
    (origin : AddrOrigin) : Option RmBytes :=
    displaced 4 [byte (64 * scale.shift + 8 * (index % 8) + low)]
    else (rm16 base (index.map (·.reg))).bind fun rm =>
    else displaced low [] (max how.least (flag (low == 5))) how.dispUnit 32 disp
    if i.reg == .rsp then none else withSib how i.scale i.reg.number disp base
    if index.any (fun i => i.scale.shift != 0) then none
    if long || how.sib then withSib how .x1 4 disp none else baseless 5 [] 32 disp
    if low == 4 || how.sib then withSib how .x1 4 disp (some base)
    let low := base.number % 8
    let low := base.number % 8
    Option Gpr → Option RmBytes
    Option RmBytes :=
    some ⟨1, rm, sib ++ [short]⟩
  (modBits rm : Nat)
  (signedBytes bits disp).map fun bytes => ⟨0, rm, sib ++ bytes⟩
  /-- The least value of `mod`. -/
  /-- The unit of a one-byte displacement. -/
  byte (64 * rm.modBits + 8 * (reg % 8) + rm.rm) :: rm.rest
  dispUnit : Nat
  else (signedBytes bits disp).map fun bytes => ⟨2, rm, sib ++ bytes⟩
  else if least <ᵇ 2 && Bits.sext 64 short * Bits.ofNat 64 unit == disp then
  if Bits.zext n (Bits.sext 64 (v.zext bits)) == v then some (v.zext bits).toBytes else none
  if least == 0 && disp == 0#64 then some ⟨0, rm, sib⟩
  if size == .b16 then address16 how disp origin else address32 long how disp origin
  least : Nat
  let short := byte (disp.toNat / unit)
  rest : List Byte
  sib : Bool
  | .rbp, none => some 6
  | .rbp, some .rdi => some 3
  | .rbp, some .rsi => some 2
  | .rbx, none => some 7
  | .rbx, some .rdi => some 1
  | .rbx, some .rsi => some 0
  | .rdi, none => some 5
  | .regs (some base) index =>
  | .regs (some base) none =>
  | .regs _ index => index.map (·.reg)
  | .regs base (some i) =>
  | .regs base _ => base
  | .regs none none =>
  | .regs none none => baseless 6 [] 16 disp
  | .rip => if long && !how.sib then baseless 5 [] 32 disp else none
  | .rip => none
  | .rip => none
  | .rsi, none => some 4
  | _ => none
  | _, _ => none
  | none => baseless 4 [byte (64 * scale.shift + 8 * (index % 8) + 5)] 32 disp
  | some base =>
-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-! Writing constants and addresses. -/
/-- A SIB index of 4 means no index, so RSP cannot be one. -/
/-- How to write an address. -/
/-- The `mod` and `rm` fields of ModRM, and the bytes after it. -/
/-- The low bits of v, if extending their sign gives it back. -/
/-- The shortest displacement from a base. -/
/-- With `mod` 0, a SIB base of 5 means no base, so RBP and R13 take a displacement. -/
@[expose] public section
def address16 (how : Writing) (disp : Bits 64) : AddrOrigin → Option RmBytes
def address32 (long : Bool) (how : Writing) (disp : Bits 64) : AddrOrigin → Option RmBytes
def addressBytes (long : Bool) (size : Size16Up) (how : Writing) (disp : Bits 64)
def baseless (rm : Nat) (sib : List Byte) (bits : Nat) (disp : Bits 64) : Option RmBytes :=
def baseOf : AddrOrigin → Option Gpr
def displaced (rm : Nat) (sib : List Byte) (least unit bits : Nat) (disp : Bits 64) :
def indexOf : AddrOrigin → Option Gpr
def modrmBytes (reg : Nat) (rm : RmBytes) : List Byte :=
def rm16 : Gpr → Option Gpr → Option Nat
def signedBytes {n : Nat} (bits : Nat) (v : Bits n) : Option (List Byte) :=
def withSib (how : Writing) (scale : Scale) (index : Nat) (disp : Bits 64) :
end X86.Encode
module
namespace X86.Encode
open Insn Decode
public import X86.Encode.Prefixes
structure RmBytes where
structure Writing where
