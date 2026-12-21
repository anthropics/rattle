-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
module

public import X86.Decode.Field
public import X86.Syntax.General

/-! Readers that only a few general-purpose instructions use. -/

@[expose] public section
namespace X86.Decode
open Insn DecodeM Field

def halfOf : Size16Up → Size32Down
  | .b16 => .b8
  | .b32 => .b16
  | .b64 => .b32

/-- The register form, which only EVEX has, swaps into the `rm` register. -/
def movbeStore (sz : Size16Up) : DecodeM Move := do
  let src ← regGpr
  regOrMem (do return .movbeLoad sz (← rmGpr) (.reg (.low src))) (.movbeStore sz · src)

/-- In map 4 ND and NF select one of four moves. APX 3.1.3.2.2. -/
def promotedMove (c : Cond) (sz : Size16Up) : DecodeM Move := do
  let r ← regGpr
  match ← nd, ← nf with
  | false, false => do return .cfcmovcc c sz (.toReg r (← rm))
  | false, true => do
    let toReg := do return CfcmovOperands.toReg (← rmGpr) (.reg (.low r))
    pure (.cfcmovcc c sz (← regOrMem toReg (.toMem · r)))
  | true, false => do return .cmovcc c sz (.into (← vvvvGpr) r) (← rm)
  | true, true => do return .cfcmovcc c sz (.select (← vvvvGpr) r (← rm))

/-- Memory is always locked, so the prefix changes nothing. -/
def exchanged {sz : Size} : DecodeM (RegMem sz) := do
  if ← isRegister then rm else do
    consume .lock
    rm

/-- Two registers other than RSP. APX 3.1.3.1.1. -/
def registerPair : DecodeM (Gpr × Gpr) := do
  consume .nd
  let first ← vvvvGpr
  let second ← rmGpr
  require ((← head).nd && first != .rsp && second != .rsp)
