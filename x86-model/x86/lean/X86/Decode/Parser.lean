















    let b ← byte
    match lenient.accepting with
    pure (b :: (← bytes n))
    | .invalid => .next k
    | .next j => .next fun b => (k b).orLenient d (j b)
    | _ => .unmodelled
  /-- Not an instruction: the processor raises #UD. -/
  /-- Only processors that show `d` go on; others raise #UD. -/
  /-- Too many bytes: the processor raises #GP. -/
  /-- Under a manual's reading the processor raises #UD here, fetching no more. -/
  bind := Parser.bind
  pure (Bits.ofBytes 64 (← bytes (bits / 8)))
  pure (Bits.sext 64 (Bits.ofBytes bits (← bytes (bits / 8))))
  pure := .ret
  | .invalid, .invalid => .invalid
  | .invalid, _ => .invalid
  | .invalid, lenient => .mayReject d lenient
  | .mayReject _ rest | .reserved _ rest => rest.accepting
  | .mayReject d rest, f => .mayReject d (rest.bind f)
  | .mayReject d rest, left => .mayReject d (rest.upTo left)
  | .mayReject other rest, lenient => .mayReject other (rest.orLenient d lenient)
  | .next _, .zero => .tooLong
  | .next k, .succ left => .next fun b => (k b).upTo left
  | .next k, b :: rest => (k b).run rest
  | .next k, f => .next fun b => (k b).bind f
  | .next k, lenient =>
  | .reserved d rest, f => .reserved d (rest.bind f)
  | .reserved d rest, left => .reserved d (rest.upTo left)
  | .reserved other rest, lenient => .reserved other (rest.orLenient d lenient)
  | .ret a, [] => some a
  | .ret a, f => f a
  | .succ n => do
  | .tooLong, _ => .tooLong
  | .unmodelled, _ => .unmodelled
  | .zero => pure []
  | _, _ => none
  | invalid
  | mayReject (d : Choice) (rest : Parser α)
  | next (k : Byte → Parser α)
  | p => p
  | p, _ => p
  | reserved (d : Choice) (rest : Parser α)
  | ret (a : α)
  | strict, _ => strict
  | tooLong
  | unmodelled
-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-! A parser that asks for one byte at a time, so the machine decides how bytes are fetched. -/
/-- Feed both parsers the same bytes. If the first rejects them, the second is used under `d`. The
/-- Stop the parser when it asks for more than `left` bytes. -/
/-- The result of a parser that takes exactly these bytes and meets no choice, or `none`. -/
@[expose] public section
case that the second ends first is not modelled. While both run, the choices in the second are
def Parser.accepting {α : Type} : Parser α → Parser α
def Parser.bind {α β : Type} : Parser α → (α → Parser β) → Parser β
def Parser.byte : Parser Byte := .next .ret
def Parser.bytes : Nat → Parser (List Byte)
def Parser.orLenient {α : Type} (d : Choice) : Parser α → Parser α → Parser α
def Parser.require (ok : Bool) : Parser Unit := if ok then pure () else .invalid
def Parser.run {α : Type} : Parser α → List Byte → Option α
def Parser.signed (bits : Nat) : Parser (Bits 64) := do
def Parser.unsigned (bits : Nat) : Parser (Bits 64) := do
def Parser.upTo {α : Type} : Parser α → (left : Nat) → Parser α
dropped, which is exact only if the first has the same choices. -/
end X86.Decode
inductive Parser (α : Type)
instance : Monad Parser where
module
namespace X86.Decode
public import X86.Base.Bits
public import X86.Config.Choice
