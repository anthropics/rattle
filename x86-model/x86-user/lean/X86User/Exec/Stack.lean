












    && 0 <ᵇ q.rsp top && top <ᵇ 2 ^ 64
    && q.auxv.all (![AT_NULL, AT_PLATFORM, AT_RANDOM, AT_EXECFN].contains ·.1)
    :: (AT_EXECFN, .ofNat 64 pathAddr) :: q.auxv
   (l.stringsAddr, cStrings q.strings)]
  (args env : List (List Byte))
  (AT_PLATFORM, .ofNat 64 (l.randomAddr + 16)) :: (AT_RANDOM, .ofNat 64 l.randomAddr)
  /-- Without the three entries that point into the stack. -/
  [(q.rsp top, q.argBlock top), (l.randomAddr, l.randomAndPlatform),
  auxv : Auxv
  let l := q.layout top
  let l := q.layout top
  let pathAddr := l.stringsAddr + (cStrings (q.args ++ q.env)).length
  let stringsAddr := top - 8 - (cStrings q.strings).length
  path : List Byte
  q.strings.all (!·.contains 0#8)
  random : Bits 128
  { random := q.random, randomAddr := stringsAddr / 16 * 16 - 23, stringsAddr }
-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-! Building the stack on which a program starts. -/
/-- What to store below `top`, with addresses. -/
@[expose] public section
def argBlock : List Byte := Stack.argBlock (q.layout top).stringsAddr q.args q.env (q.fullAuxv top)
def fullAuxv : Auxv :=
def layout : Layout :=
def pieces : List (Nat × List Byte) :=
def rsp : Nat := ((q.layout top).randomAddr - (q.argBlock top).length) / 16 * 16
def strings : List (List Byte) := q.args ++ q.env ++ [q.path]
def valid : Bool :=
end Args
end X86.User.Linux.Stack
module
namespace Args
namespace X86.User.Linux.Stack
public import X86User.Linux.Execve.Stack
structure Args where
variable (q : Args) (top : Nat)
