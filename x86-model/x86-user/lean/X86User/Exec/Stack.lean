-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
module

public import X86User.Linux.Execve.Stack

/-! Building the stack on which a program starts. -/

@[expose] public section
namespace X86.User.Linux.Stack

structure Args where
  path : List Byte
  (args env : List (List Byte))
  random : Bits 128
  /-- Without the three entries that point into the stack. -/
  auxv : Auxv

namespace Args
variable (q : Args) (top : Nat)

def strings : List (List Byte) := q.args ++ q.env ++ [q.path]

def layout : Layout :=
  let stringsAddr := top - 8 - (cStrings q.strings).length
