

        EXPRESSION is in postfix, as in 1 2 add 7 mul neg. It has signed 64-bit integers and\n\
        neg, not, add, sub, mul, and, or, xor."
      return 1
    guard (-2 ^ 63 ≤ n ∧ n < 2 ^ 63)
    IO.eprintln "The expression is too large."
    let n ← word.toInt?
    parse (.const (.ofInt n) :: stack) rest
    return 1
    | IO.eprintln "usage: compile EXPRESSION > program\n\
  let file := executable e
  let out ← IO.getStdout
  let some e := parse [] args
  out.flush
  out.write (file.map (⟨·⟩)).toByteArray
  return 0
  unless fits file.length do
  | [e], [] => e
  | _, [] => none
  | b :: a :: stack, "add" :: rest => parse (.bin .add a b :: stack) rest
  | b :: a :: stack, "and" :: rest => parse (.bin .and a b :: stack) rest
  | b :: a :: stack, "mul" :: rest => parse (.bin .mul a b :: stack) rest
  | b :: a :: stack, "or" :: rest => parse (.bin .or a b :: stack) rest
  | b :: a :: stack, "sub" :: rest => parse (.bin .sub a b :: stack) rest
  | b :: a :: stack, "xor" :: rest => parse (.bin .xor a b :: stack) rest
  | e :: stack, "neg" :: rest => parse (.un .neg e :: stack) rest
  | e :: stack, "not" :: rest => parse (.un .not e :: stack) rest
  | stack, word :: rest => do
-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-- Reads postfix notation, in which operands come before their operator. -/
def main (args : List String) : IO UInt32 := do
def parse : List Expr → List String → Option Expr
import X86Demo.Compiler
open X86.Demo
