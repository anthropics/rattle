-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
module

public import X86.Base.Bits
public import X86.Config.Choice

/-! A parser that asks for one byte at a time, so the machine decides how bytes are fetched. -/

@[expose] public section
namespace X86.Decode

inductive Parser (α : Type)
  | ret (a : α)
  /-- Not an instruction: the processor raises #UD. -/
  | invalid
  /-- Too many bytes: the processor raises #GP. -/
  | tooLong
  | unmodelled
  /-- Only processors that show `d` go on; others raise #UD. -/
  | mayReject (d : Choice) (rest : Parser α)
  /-- Under a manual's reading the processor raises #UD here, fetching no more. -/
  | reserved (d : Choice) (rest : Parser α)
  | next (k : Byte → Parser α)

def Parser.bind {α β : Type} : Parser α → (α → Parser β) → Parser β
  | .ret a, f => f a
  | .invalid, _ => .invalid
  | .tooLong, _ => .tooLong
  | .unmodelled, _ => .unmodelled
  | .mayReject d rest, f => .mayReject d (rest.bind f)
  | .reserved d rest, f => .reserved d (rest.bind f)
  | .next k, f => .next fun b => (k b).bind f

instance : Monad Parser where
  pure := .ret
  bind := Parser.bind

def Parser.byte : Parser Byte := .next .ret

def Parser.bytes : Nat → Parser (List Byte)
  | .zero => pure []
  | .succ n => do
    let b ← byte
