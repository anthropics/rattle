-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import X86Demo.Compiler
open X86.Demo

/-- Reads postfix notation, in which operands come before their operator. -/
def parse : List Expr → List String → Option Expr
  | [e], [] => e
  | e :: stack, "neg" :: rest => parse (.un .neg e :: stack) rest
  | e :: stack, "not" :: rest => parse (.un .not e :: stack) rest
  | b :: a :: stack, "add" :: rest => parse (.bin .add a b :: stack) rest
  | b :: a :: stack, "sub" :: rest => parse (.bin .sub a b :: stack) rest
  | b :: a :: stack, "mul" :: rest => parse (.bin .mul a b :: stack) rest
  | b :: a :: stack, "and" :: rest => parse (.bin .and a b :: stack) rest
  | b :: a :: stack, "or" :: rest => parse (.bin .or a b :: stack) rest
  | b :: a :: stack, "xor" :: rest => parse (.bin .xor a b :: stack) rest
  | stack, word :: rest => do
    let n ← word.toInt?
